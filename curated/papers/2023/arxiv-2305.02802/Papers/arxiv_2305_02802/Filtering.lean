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

public import Papers.arxiv_2305_02802.FourierTransform

/-!
# Spectral DQFT Filtering, Ideal Band Filters, and Non-Commutative Circular Convolution

This module formalizes frequency-domain Dual-Quaternion Fourier Transform (DQFT) filtering,
low-pass, high-pass, and range-pass spectral filters, discrete circular convolution on
`Fin M → DualNumber ℍ[ℝ]`, the exact non-commutative Pei–Ding–Chang simplex/perplex convolution
identities, commuting-kernel convolution-product theorems, counterexamples to unrestricted
pointwise frequency multiplication, and a joint synthesis theorem on 3D rigid-body motion
trajectories from `arXiv:2305.02802v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.02802».dqftFilterRight`, `Papers.«arxiv-2305.02802».dqftFilterLeft`:
  right-sided and left-sided spectral multiplier filters `IDQFT (u ↦ w u • DQFT f u)` on
  `Fin M → DualNumber ℍ[ℝ]`, with signal and weight `ℝ`-linearity, all-pass identity
  (`dqftFilterRight_const_one`, `dqftFilterLeft_const_one`), spectral transfer equations
  (`dqftRight_dqftFilterRight`, `dqftLeft_dqftFilterLeft`), multiplicative composition
  (`dqftFilterRight_comp`, `dqftFilterLeft_comp`), dual-squared magnitude Parseval scaling
  (`sum_dualSqMag_dqftFilterRight`, `sum_dualSqMag_dqftFilterLeft`), and primal `L²` attenuation
  (`sum_norm_fst_sq_dqftFilterRight_le`, `sum_norm_fst_sq_dqftFilterLeft_le`).
* `Papers.«arxiv-2305.02802».lowPassWeight`, `Papers.«arxiv-2305.02802».highPassWeight`,
  `Papers.«arxiv-2305.02802».rangePassWeight`, `Papers.«arxiv-2305.02802».dqftLowPassRight`,
  `Papers.«arxiv-2305.02802».dqftLowPassLeft`, `Papers.«arxiv-2305.02802».dqftHighPassRight`,
  `Papers.«arxiv-2305.02802».dqftHighPassLeft`, `Papers.«arxiv-2305.02802».dqftRangePassRight`,
  `Papers.«arxiv-2305.02802».dqftRangePassLeft`: ideal low-pass, high-pass, and range-pass DQFT
  filters satisfying complementary reconstruction, idempotence, mutual annihilation, factorization
  of range-pass into high-pass and low-pass, and exact `dualSqMag` Pythagorean conservation
  (`sum_dualSqMag_lowPass_add_highPass`).
* `Papers.«arxiv-2305.02802».finModSub`, `Papers.«arxiv-2305.02802».circConv`,
  `Papers.«arxiv-2305.02802».simplexPart`, `Papers.«arxiv-2305.02802».perplexPart`,
  `Papers.«arxiv-2305.02802».dqftRight_circConv`, `Papers.«arxiv-2305.02802».dqftLeft_circConv`:
  modular index subtraction without `[NeZero M]`, discrete circular convolution, `μ`-commuting
  (simplex) and `μ`-anticommuting (perplex) projections, and the general non-commutative DQFT
  convolution theorem.
* `Papers.«arxiv-2305.02802».dqftRight_circConv_of_commute`,
  `Papers.«arxiv-2305.02802».dqftLeft_circConv_of_commute`,
  `Papers.«arxiv-2305.02802».filterImpulseRight`, `Papers.«arxiv-2305.02802».filterImpulseLeft`,
  `Papers.«arxiv-2305.02802».dqftFilterRight_eq_circConv`,
  `Papers.«arxiv-2305.02802».dqftFilterLeft_eq_circConv`: reduction of DQFT circular convolution
  to scaled frequency-domain multiplication for `μ`-commuting kernels and spatial realization of
  real-weighted spectral filters as circular convolutions.
* `Papers.«arxiv-2305.02802».exists_signals_dqftRight_circConv_ne_mul`,
  `Papers.«arxiv-2305.02802».exists_signals_dqftLeft_circConv_ne_mul`,
  `Papers.«arxiv-2305.02802».exists_unitSignals_dqftRight_circConv_ne_mul`: counterexamples on
  `M = 4` along `canonicalDualAxis = i + ε j` showing that unrestricted circular convolution does
  not correspond to a single frequency-domain product.
* `Papers.«arxiv-2305.02802».rigidMotionSample`,
  `Papers.«arxiv-2305.02802».intendedDomain_dqft_filtering_synthesis`: explicit 4-sample 3D
  rigid-motion trajectory simultaneously witnessing unit-dual-quaternion kinematics, two-sided
  DQFT inversion, `dualSqMag` Parseval conservation, non-trivial low-pass / high-pass splitting,
  and spatial circular-convolution realization.

## Source correspondence

Corresponds to `arXiv:2305.02802v1` (`paper.tex`), Section 4.1
("DQFT Filtering", lines 831–859):
* Frequency-domain filtering and inverse DQFT reconstruction (`paper.tex`, lines 834–837):
  `dqftFilterRight`, `dqftFilterLeft`, `dqftFilterRight_const_one`, `dqftRight_dqftFilterRight`,
  `dqftFilterRight_comp`, `sum_dualSqMag_dqftFilterRight`, `sum_norm_fst_sq_dqftFilterRight_le`.
* Spatial convolution vs. frequency-domain multiplication (`paper.tex`, line 835, citing
  Pei–Ding–Chang 2001): `circConv`, `simplexPart`, `perplexPart`, `dqftRight_circConv`,
  `dqftLeft_circConv`, `dqftRight_circConv_of_commute`, `dqftLeft_circConv_of_commute`,
  `filterImpulseRight`, `dqftFilterRight_eq_circConv`, `dqftFilterLeft_eq_circConv`.
* DQFT low-pass and high-pass filters (`paper.tex`, lines 847–852): `lowPassWeight`,
  `highPassWeight`, `dqftLowPassRight`, `dqftLowPassLeft`, `dqftHighPassRight`,
  `dqftHighPassLeft`, `dqftLowPassRight_add_dqftHighPassRight`,
  `dqftHighPassRight_eq_sub_dqftLowPassRight`, `sum_dualSqMag_lowPass_add_highPass`.
* DQFT range-pass filter (`paper.tex`, lines 853–858): `rangePassWeight`, `dqftRangePassRight`,
  `dqftRangePassLeft`, `dqftLowPassRight_dqftHighPassRight_eq_rangePass`,
  `dqftHighPassRight_dqftLowPassRight_eq_rangePass`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02802

open scoped Quaternion RealInnerProductSpace

/-! ### 1. Frequency-Domain Spectral Multiplier Filtering -/

/-- Right-sided spectral DQFT multiplier filter: transforms `f` via `dqftRight M μ`, scales each
frequency bin `u` by the real weight `w u`, and reconstructs via `idqftRight M μ`. -/
def dqftFilterRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  idqftRight M μ (fun u ↦ w u • dqftRight M μ f u)

/-- Left-sided spectral DQFT multiplier filter: transforms `f` via `dqftLeft M μ`, scales each
frequency bin `u` by the real weight `w u`, and reconstructs via `idqftLeft M μ`. -/
def dqftFilterLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  idqftLeft M μ (fun u ↦ w u • dqftLeft M μ f u)

/-- Function-level unfolding formula for `dqftFilterRight`. -/
theorem dqftFilterRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w f = idqftRight M μ (fun u ↦ w u • dqftRight M μ f u) := by rfl

/-- Pointwise evaluation formula for `dqftFilterRight`. -/
theorem dqftFilterRight_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) (x : Fin M) :
    dqftFilterRight M μ w f x = idqftRight M μ (fun u ↦ w u • dqftRight M μ f u) x := by rfl

/-- Function-level unfolding formula for `dqftFilterLeft`. -/
theorem dqftFilterLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w f = idqftLeft M μ (fun u ↦ w u • dqftLeft M μ f u) := by rfl

/-- Pointwise evaluation formula for `dqftFilterLeft`. -/
theorem dqftFilterLeft_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) (x : Fin M) :
    dqftFilterLeft M μ w f x = idqftLeft M μ (fun u ↦ w u • dqftLeft M μ f u) x := by rfl

/-- `dqftFilterRight` maps the zero signal to zero. -/
@[simp]
theorem dqftFilterRight_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) :
    dqftFilterRight M μ w 0 = 0 := by
  rw [dqftFilterRight_def]
  simp only [dqftRight_zero, Pi.zero_apply, smul_zero]
  exact idqftRight_zero M μ

/-- `dqftFilterRight` preserves signal addition. -/
theorem dqftFilterRight_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w (f + g) = dqftFilterRight M μ w f + dqftFilterRight M μ w g := by
  rw [dqftFilterRight_def, dqftFilterRight_def, dqftFilterRight_def, ← idqftRight_add]
  exact congrArg (idqftRight M μ)
    (funext fun u ↦ by rw [dqftRight_add, Pi.add_apply, smul_add]; rfl)

/-- `dqftFilterRight` preserves signal subtraction. -/
theorem dqftFilterRight_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w (f - g) = dqftFilterRight M μ w f - dqftFilterRight M μ w g := by
  rw [dqftFilterRight_def, dqftFilterRight_def, dqftFilterRight_def, ← idqftRight_sub]
  exact congrArg (idqftRight M μ)
    (funext fun u ↦ by rw [dqftRight_sub, Pi.sub_apply, smul_sub]; rfl)

/-- `dqftFilterRight` is `ℝ`-homogeneous in the input signal. -/
theorem dqftFilterRight_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (r : ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w (r • f) = r • dqftFilterRight M μ w f := by
  rw [dqftFilterRight_def, dqftFilterRight_def, ← idqftRight_smul]
  exact congrArg (idqftRight M μ)
    (funext fun u ↦ by rw [dqftRight_smul, Pi.smul_apply, Pi.smul_apply, smul_comm])

/-- `dqftFilterLeft` maps the zero signal to zero. -/
@[simp]
theorem dqftFilterLeft_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) :
    dqftFilterLeft M μ w 0 = 0 := by
  rw [dqftFilterLeft_def]
  simp only [dqftLeft_zero, Pi.zero_apply, smul_zero]
  exact idqftLeft_zero M μ

/-- `dqftFilterLeft` preserves signal addition. -/
theorem dqftFilterLeft_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w (f + g) = dqftFilterLeft M μ w f + dqftFilterLeft M μ w g := by
  rw [dqftFilterLeft_def, dqftFilterLeft_def, dqftFilterLeft_def, ← idqftLeft_add]
  exact congrArg (idqftLeft M μ)
    (funext fun u ↦ by rw [dqftLeft_add, Pi.add_apply, smul_add]; rfl)

/-- `dqftFilterLeft` preserves signal subtraction. -/
theorem dqftFilterLeft_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ)
    (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w (f - g) = dqftFilterLeft M μ w f - dqftFilterLeft M μ w g := by
  rw [dqftFilterLeft_def, dqftFilterLeft_def, dqftFilterLeft_def, ← idqftLeft_sub]
  exact congrArg (idqftLeft M μ)
    (funext fun u ↦ by rw [dqftLeft_sub, Pi.sub_apply, smul_sub]; rfl)

/-- `dqftFilterLeft` is `ℝ`-homogeneous in the input signal. -/
theorem dqftFilterLeft_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (r : ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w (r • f) = r • dqftFilterLeft M μ w f := by
  rw [dqftFilterLeft_def, dqftFilterLeft_def, ← idqftLeft_smul]
  exact congrArg (idqftLeft M μ)
    (funext fun u ↦ by rw [dqftLeft_smul, Pi.smul_apply, Pi.smul_apply, smul_comm])

/-- Zero spectral weight annihilates every signal under `dqftFilterRight`. -/
@[simp]
theorem dqftFilterRight_zero_weight (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ 0 f = 0 := by
  rw [dqftFilterRight_def]
  simp only [Pi.zero_apply, zero_smul]
  exact idqftRight_zero M μ

/-- Zero spectral weight annihilates every signal under `dqftFilterLeft`. -/
@[simp]
theorem dqftFilterLeft_zero_weight (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ 0 f = 0 := by
  rw [dqftFilterLeft_def]
  simp only [Pi.zero_apply, zero_smul]
  exact idqftLeft_zero M μ

/-- Additivity of `dqftFilterRight` in the spectral weight `w`. -/
theorem dqftFilterRight_add_weight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w₁ w₂ : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ (w₁ + w₂) f = dqftFilterRight M μ w₁ f + dqftFilterRight M μ w₂ f := by
  rw [dqftFilterRight_def, dqftFilterRight_def, dqftFilterRight_def, ← idqftRight_add]
  exact congrArg (idqftRight M μ) (funext fun u ↦ by rw [Pi.add_apply, add_smul, Pi.add_apply])

/-- Additivity of `dqftFilterLeft` in the spectral weight `w`. -/
theorem dqftFilterLeft_add_weight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w₁ w₂ : Fin M → ℝ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ (w₁ + w₂) f = dqftFilterLeft M μ w₁ f + dqftFilterLeft M μ w₂ f := by
  rw [dqftFilterLeft_def, dqftFilterLeft_def, dqftFilterLeft_def, ← idqftLeft_add]
  exact congrArg (idqftLeft M μ) (funext fun u ↦ by rw [Pi.add_apply, add_smul, Pi.add_apply])

/-- All-pass reconstruction for `dqftFilterRight` under unit constant weight when `μ ^ 2 = -1`. -/
theorem dqftFilterRight_const_one {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ (fun _ ↦ 1) f = f := by
  rw [dqftFilterRight_def]
  simp only [one_smul]
  exact idqftRight_dqftRight hμ f

/-- All-pass reconstruction for `dqftFilterLeft` under unit constant weight when `μ ^ 2 = -1`. -/
theorem dqftFilterLeft_const_one {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ (fun _ ↦ 1) f = f := by
  rw [dqftFilterLeft_def]
  simp only [one_smul]
  exact idqftLeft_dqftLeft hμ f

/-- Frequency-domain transfer equation for `dqftFilterRight` whenever `μ ^ 2 = -1`. -/
theorem dqftRight_dqftFilterRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) (u : Fin M) :
    dqftRight M μ (dqftFilterRight M μ w f) u = w u • dqftRight M μ f u := by
  rw [dqftFilterRight_def, dqftRight_idqftRight hμ]

/-- Frequency-domain transfer equation for `dqftFilterLeft` whenever `μ ^ 2 = -1`. -/
theorem dqftLeft_dqftFilterLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) (u : Fin M) :
    dqftLeft M μ (dqftFilterLeft M μ w f) u = w u • dqftLeft M μ f u := by
  rw [dqftFilterLeft_def, dqftLeft_idqftLeft hμ]

/-- Multiplicative composition law for `dqftFilterRight` whenever `μ ^ 2 = -1`. -/
theorem dqftFilterRight_comp {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w₁ w₂ : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w₁ (dqftFilterRight M μ w₂ f) =
      dqftFilterRight M μ (fun u ↦ w₁ u * w₂ u) f := by
  rw [dqftFilterRight_def M μ w₁, dqftFilterRight_def M μ (fun u ↦ w₁ u * w₂ u)]
  exact congrArg (idqftRight M μ) (funext fun u ↦ by rw [dqftRight_dqftFilterRight hμ, smul_smul])

/-- Multiplicative composition law for `dqftFilterLeft` whenever `μ ^ 2 = -1`. -/
theorem dqftFilterLeft_comp {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w₁ w₂ : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w₁ (dqftFilterLeft M μ w₂ f) =
      dqftFilterLeft M μ (fun u ↦ w₁ u * w₂ u) f := by
  rw [dqftFilterLeft_def M μ w₁, dqftFilterLeft_def M μ (fun u ↦ w₁ u * w₂ u)]
  exact congrArg (idqftLeft M μ) (funext fun u ↦ by rw [dqftLeft_dqftFilterLeft hμ, smul_smul])

/-- Spectral Parseval identity for `dqftFilterRight` in terms of `dualSqMag` when `μ ^ 2 = -1`. -/
theorem sum_dualSqMag_dqftFilterRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, dualSqMag (dqftFilterRight M μ w f x)) =
      ∑ u : Fin M, (w u ^ 2) • dualSqMag (dqftRight M μ f u) := by
  rw [dqftFilterRight_def,
    sum_dualSqMag_idqftRight (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ)]
  simp_rw [dualSqMag_smul]

/-- Spectral Parseval identity for `dqftFilterLeft` in terms of `dualSqMag` when `μ ^ 2 = -1`. -/
theorem sum_dualSqMag_dqftFilterLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, dualSqMag (dqftFilterLeft M μ w f x)) =
      ∑ u : Fin M, (w u ^ 2) • dualSqMag (dqftLeft M μ f u) := by
  rw [dqftFilterLeft_def,
    sum_dualSqMag_idqftLeft (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ)]
  simp_rw [dualSqMag_smul]

private lemma re_sum_quat_local {ι : Type*} (s : Finset ι) (g : ι → ℍ[ℝ]) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

/-- Primal `L²` energy formula for `dqftFilterRight` whenever `μ ^ 2 = -1`. -/
theorem sum_norm_fst_sq_dqftFilterRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, ‖(dqftFilterRight M μ w f x).fst‖ ^ 2) =
      ∑ u : Fin M, w u ^ 2 * ‖(dqftRight M μ f u).fst‖ ^ 2 := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) (sum_dualSqMag_dqftFilterRight hμ w f)
  simpa [TrivSqZeroExt.fst_sum, re_sum_quat_local, fst_dualSqMag, -Quaternion.coe_pow] using h

/-- Primal `L²` energy formula for `dqftFilterLeft` whenever `μ ^ 2 = -1`. -/
theorem sum_norm_fst_sq_dqftFilterLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, ‖(dqftFilterLeft M μ w f x).fst‖ ^ 2) =
      ∑ u : Fin M, w u ^ 2 * ‖(dqftLeft M μ f u).fst‖ ^ 2 := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) (sum_dualSqMag_dqftFilterLeft hμ w f)
  simpa [TrivSqZeroExt.fst_sum, re_sum_quat_local, fst_dualSqMag, -Quaternion.coe_pow] using h

/-- Primal `L²` energy attenuation for `dqftFilterRight` under contractive weights `|w u| ≤ 1`
whenever `μ ^ 2 = -1`. -/
theorem sum_norm_fst_sq_dqftFilterRight_le {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    {w : Fin M → ℝ} (hw : ∀ u, |w u| ≤ 1) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, ‖(dqftFilterRight M μ w f x).fst‖ ^ 2) ≤
      ∑ x : Fin M, ‖(f x).fst‖ ^ 2 := by
  rw [sum_norm_fst_sq_dqftFilterRight hμ,
    ← sum_norm_fst_sq_dqftRight (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ) f]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hb := abs_le.mp (hw u)
  have hw_sq : w u ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  exact mul_le_of_le_one_left (sq_nonneg _) hw_sq

/-- Primal `L²` energy attenuation for `dqftFilterLeft` under contractive weights `|w u| ≤ 1`
whenever `μ ^ 2 = -1`. -/
theorem sum_norm_fst_sq_dqftFilterLeft_le {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    {w : Fin M → ℝ} (hw : ∀ u, |w u| ≤ 1) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, ‖(dqftFilterLeft M μ w f x).fst‖ ^ 2) ≤
      ∑ x : Fin M, ‖(f x).fst‖ ^ 2 := by
  rw [sum_norm_fst_sq_dqftFilterLeft hμ,
    ← sum_norm_fst_sq_dqftLeft (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ) f]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hb := abs_le.mp (hw u)
  have hw_sq : w u ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  exact mul_le_of_le_one_left (sq_nonneg _) hw_sq

/-! ### 2. DQFT Low-Pass, High-Pass, and Range-Pass Filters -/

/-- Ideal low-pass spectral indicator weight on `Fin M`, retaining frequency bins `u < cutoff`. -/
def lowPassWeight (M cutoff : ℕ) (u : Fin M) : ℝ :=
  if u.val < cutoff then 1 else 0

/-- Ideal high-pass spectral indicator weight on `Fin M`, retaining frequency bins `cutoff ≤ u`. -/
def highPassWeight (M cutoff : ℕ) (u : Fin M) : ℝ :=
  if cutoff ≤ u.val then 1 else 0

/-- Ideal range-pass spectral indicator weight on `Fin M`, retaining `low ≤ u < high`. -/
def rangePassWeight (M low high : ℕ) (u : Fin M) : ℝ :=
  if low ≤ u.val ∧ u.val < high then 1 else 0

/-- Unfolding formula for `lowPassWeight`. -/
theorem lowPassWeight_def (M cutoff : ℕ) (u : Fin M) :
    lowPassWeight M cutoff u = if u.val < cutoff then 1 else 0 := by rfl

/-- Unfolding formula for `highPassWeight`. -/
theorem highPassWeight_def (M cutoff : ℕ) (u : Fin M) :
    highPassWeight M cutoff u = if cutoff ≤ u.val then 1 else 0 := by rfl

/-- Unfolding formula for `rangePassWeight`. -/
theorem rangePassWeight_def (M low high : ℕ) (u : Fin M) :
    rangePassWeight M low high u = if low ≤ u.val ∧ u.val < high then 1 else 0 := by rfl

/-- Pointwise partition of unity `lowPassWeight + highPassWeight = 1`. -/
theorem lowPassWeight_add_highPassWeight (M cutoff : ℕ) (u : Fin M) :
    lowPassWeight M cutoff u + highPassWeight M cutoff u = 1 := by
  by_cases h : u.val < cutoff
  · simp [lowPassWeight_def, highPassWeight_def, h, not_le.mpr h]
  · simp [lowPassWeight_def, highPassWeight_def, h, Nat.le_of_not_lt h]

private lemma lowPassWeight_mul_self (M cutoff : ℕ) (u : Fin M) :
    lowPassWeight M cutoff u * lowPassWeight M cutoff u = lowPassWeight M cutoff u := by
  by_cases h : u.val < cutoff <;> simp [lowPassWeight_def, h]

private lemma highPassWeight_mul_self (M cutoff : ℕ) (u : Fin M) :
    highPassWeight M cutoff u * highPassWeight M cutoff u = highPassWeight M cutoff u := by
  by_cases h : cutoff ≤ u.val <;> simp [highPassWeight_def, h]

private lemma rangePassWeight_mul_self (M low high : ℕ) (u : Fin M) :
    rangePassWeight M low high u * rangePassWeight M low high u =
      rangePassWeight M low high u := by
  by_cases h : low ≤ u.val ∧ u.val < high <;> simp [rangePassWeight_def, h]

private lemma lowPassWeight_mul_highPassWeight (M cutoff : ℕ) (u : Fin M) :
    lowPassWeight M cutoff u * highPassWeight M cutoff u = 0 := by
  by_cases h : u.val < cutoff
  · simp [lowPassWeight_def, highPassWeight_def, h, not_le.mpr h]
  · simp [lowPassWeight_def, highPassWeight_def, h]

private lemma lowPassWeight_mul_highPassWeight_eq_rangePassWeight (M low high : ℕ) (u : Fin M) :
    lowPassWeight M high u * highPassWeight M low u = rangePassWeight M low high u := by
  by_cases h1 : u.val < high <;> by_cases h2 : low ≤ u.val <;>
    simp [lowPassWeight_def, highPassWeight_def, rangePassWeight_def, h1, h2]

/-- Right-sided ideal DQFT low-pass filter retaining frequencies below `cutoff`. -/
def dqftLowPassRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterRight M μ (lowPassWeight M cutoff) f

/-- Left-sided ideal DQFT low-pass filter retaining frequencies below `cutoff`. -/
def dqftLowPassLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterLeft M μ (lowPassWeight M cutoff) f

/-- Right-sided ideal DQFT high-pass filter retaining frequencies at or above `cutoff`. -/
def dqftHighPassRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterRight M μ (highPassWeight M cutoff) f

/-- Left-sided ideal DQFT high-pass filter retaining frequencies at or above `cutoff`. -/
def dqftHighPassLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterLeft M μ (highPassWeight M cutoff) f

/-- Right-sided ideal DQFT range-pass filter retaining frequencies in `[low, high)`. -/
def dqftRangePassRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (low high : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterRight M μ (rangePassWeight M low high) f

/-- Left-sided ideal DQFT range-pass filter retaining frequencies in `[low, high)`. -/
def dqftRangePassLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (low high : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) : Fin M → DualNumber ℍ[ℝ] :=
  dqftFilterLeft M μ (rangePassWeight M low high) f

/-- Unfolding equation for `dqftLowPassRight`. -/
theorem dqftLowPassRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassRight M μ cutoff f = dqftFilterRight M μ (lowPassWeight M cutoff) f := by rfl

/-- Unfolding equation for `dqftLowPassLeft`. -/
theorem dqftLowPassLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassLeft M μ cutoff f = dqftFilterLeft M μ (lowPassWeight M cutoff) f := by rfl

/-- Unfolding equation for `dqftHighPassRight`. -/
theorem dqftHighPassRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassRight M μ cutoff f = dqftFilterRight M μ (highPassWeight M cutoff) f := by rfl

/-- Unfolding equation for `dqftHighPassLeft`. -/
theorem dqftHighPassLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (cutoff : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassLeft M μ cutoff f = dqftFilterLeft M μ (highPassWeight M cutoff) f := by rfl

/-- Unfolding equation for `dqftRangePassRight`. -/
theorem dqftRangePassRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (low high : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRangePassRight M μ low high f = dqftFilterRight M μ (rangePassWeight M low high) f := by
  rfl

/-- Unfolding equation for `dqftRangePassLeft`. -/
theorem dqftRangePassLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (low high : ℕ)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRangePassLeft M μ low high f = dqftFilterLeft M μ (rangePassWeight M low high) f := by
  rfl

/-- Complementary signal decomposition `dqftLowPassRight + dqftHighPassRight = id` whenever
`μ ^ 2 = -1`. -/
theorem dqftLowPassRight_add_dqftHighPassRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassRight M μ cutoff f + dqftHighPassRight M μ cutoff f = f := by
  have hw : lowPassWeight M cutoff + highPassWeight M cutoff = fun _ ↦ 1 :=
    funext (lowPassWeight_add_highPassWeight M cutoff)
  rw [dqftLowPassRight_def, dqftHighPassRight_def, ← dqftFilterRight_add_weight, hw,
    dqftFilterRight_const_one hμ]

/-- Complementary signal decomposition `dqftLowPassLeft + dqftHighPassLeft = id` whenever
`μ ^ 2 = -1`. -/
theorem dqftLowPassLeft_add_dqftHighPassLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassLeft M μ cutoff f + dqftHighPassLeft M μ cutoff f = f := by
  have hw : lowPassWeight M cutoff + highPassWeight M cutoff = fun _ ↦ 1 :=
    funext (lowPassWeight_add_highPassWeight M cutoff)
  rw [dqftLowPassLeft_def, dqftHighPassLeft_def, ← dqftFilterLeft_add_weight, hw,
    dqftFilterLeft_const_one hμ]

/-- Inversion of `dqftLowPassRight` to obtain `dqftHighPassRight` as `f - dqftLowPassRight`
whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassRight_eq_sub_dqftLowPassRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassRight M μ cutoff f = f - dqftLowPassRight M μ cutoff f :=
  eq_sub_of_add_eq' (dqftLowPassRight_add_dqftHighPassRight hμ cutoff f)

/-- Inversion of `dqftLowPassLeft` to obtain `dqftHighPassLeft` as `f - dqftLowPassLeft`
whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassLeft_eq_sub_dqftLowPassLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassLeft M μ cutoff f = f - dqftLowPassLeft M μ cutoff f :=
  eq_sub_of_add_eq' (dqftLowPassLeft_add_dqftHighPassLeft hμ cutoff f)

/-- Idempotence of `dqftLowPassRight` whenever `μ ^ 2 = -1`. -/
theorem dqftLowPassRight_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassRight M μ cutoff (dqftLowPassRight M μ cutoff f) =
      dqftLowPassRight M μ cutoff f := by
  rw [dqftLowPassRight_def, dqftLowPassRight_def, dqftFilterRight_comp hμ]
  simp only [lowPassWeight_mul_self]

/-- Idempotence of `dqftLowPassLeft` whenever `μ ^ 2 = -1`. -/
theorem dqftLowPassLeft_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassLeft M μ cutoff (dqftLowPassLeft M μ cutoff f) =
      dqftLowPassLeft M μ cutoff f := by
  rw [dqftLowPassLeft_def, dqftLowPassLeft_def, dqftFilterLeft_comp hμ]
  simp only [lowPassWeight_mul_self]

/-- Idempotence of `dqftHighPassRight` whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassRight_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassRight M μ cutoff (dqftHighPassRight M μ cutoff f) =
      dqftHighPassRight M μ cutoff f := by
  rw [dqftHighPassRight_def, dqftHighPassRight_def, dqftFilterRight_comp hμ]
  simp only [highPassWeight_mul_self]

/-- Idempotence of `dqftHighPassLeft` whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassLeft_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassLeft M μ cutoff (dqftHighPassLeft M μ cutoff f) =
      dqftHighPassLeft M μ cutoff f := by
  rw [dqftHighPassLeft_def, dqftHighPassLeft_def, dqftFilterLeft_comp hμ]
  simp only [highPassWeight_mul_self]

/-- Idempotence of `dqftRangePassRight` whenever `μ ^ 2 = -1`. -/
theorem dqftRangePassRight_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRangePassRight M μ low high (dqftRangePassRight M μ low high f) =
      dqftRangePassRight M μ low high f := by
  rw [dqftRangePassRight_def, dqftRangePassRight_def, dqftFilterRight_comp hμ]
  simp only [rangePassWeight_mul_self]

/-- Idempotence of `dqftRangePassLeft` whenever `μ ^ 2 = -1`. -/
theorem dqftRangePassLeft_idem {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRangePassLeft M μ low high (dqftRangePassLeft M μ low high f) =
      dqftRangePassLeft M μ low high f := by
  rw [dqftRangePassLeft_def, dqftRangePassLeft_def, dqftFilterLeft_comp hμ]
  simp only [rangePassWeight_mul_self]

/-- Mutual annihilation of `dqftLowPassRight` and `dqftHighPassRight` at the same cutoff whenever
`μ ^ 2 = -1`. -/
theorem dqftLowPassRight_dqftHighPassRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassRight M μ cutoff (dqftHighPassRight M μ cutoff f) = 0 := by
  have hw : (fun u ↦ lowPassWeight M cutoff u * highPassWeight M cutoff u) = 0 :=
    funext (lowPassWeight_mul_highPassWeight M cutoff)
  rw [dqftLowPassRight_def, dqftHighPassRight_def, dqftFilterRight_comp hμ, hw,
    dqftFilterRight_zero_weight]

/-- Mutual annihilation of `dqftLowPassLeft` and `dqftHighPassLeft` at the same cutoff whenever
`μ ^ 2 = -1`. -/
theorem dqftLowPassLeft_dqftHighPassLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassLeft M μ cutoff (dqftHighPassLeft M μ cutoff f) = 0 := by
  have hw : (fun u ↦ lowPassWeight M cutoff u * highPassWeight M cutoff u) = 0 :=
    funext (lowPassWeight_mul_highPassWeight M cutoff)
  rw [dqftLowPassLeft_def, dqftHighPassLeft_def, dqftFilterLeft_comp hμ, hw,
    dqftFilterLeft_zero_weight]

/-- Mutual annihilation of `dqftHighPassRight` and `dqftLowPassRight` at the same cutoff whenever
`μ ^ 2 = -1`. -/
theorem dqftHighPassRight_dqftLowPassRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassRight M μ cutoff (dqftLowPassRight M μ cutoff f) = 0 := by
  have hw : (fun u ↦ highPassWeight M cutoff u * lowPassWeight M cutoff u) = 0 :=
    funext fun u ↦ (mul_comm _ _).trans (lowPassWeight_mul_highPassWeight M cutoff u)
  rw [dqftHighPassRight_def, dqftLowPassRight_def, dqftFilterRight_comp hμ, hw,
    dqftFilterRight_zero_weight]

/-- Mutual annihilation of `dqftHighPassLeft` and `dqftLowPassLeft` at the same cutoff whenever
`μ ^ 2 = -1`. -/
theorem dqftHighPassLeft_dqftLowPassLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassLeft M μ cutoff (dqftLowPassLeft M μ cutoff f) = 0 := by
  have hw : (fun u ↦ highPassWeight M cutoff u * lowPassWeight M cutoff u) = 0 :=
    funext fun u ↦ (mul_comm _ _).trans (lowPassWeight_mul_highPassWeight M cutoff u)
  rw [dqftHighPassLeft_def, dqftLowPassLeft_def, dqftFilterLeft_comp hμ, hw,
    dqftFilterLeft_zero_weight]

/-- Realization of `dqftRangePassRight` as `dqftLowPassRight M μ high` composed with
`dqftHighPassRight M μ low` whenever `μ ^ 2 = -1`. -/
theorem dqftLowPassRight_dqftHighPassRight_eq_rangePass {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassRight M μ high (dqftHighPassRight M μ low f) =
      dqftRangePassRight M μ low high f := by
  rw [dqftLowPassRight_def, dqftHighPassRight_def, dqftRangePassRight_def, dqftFilterRight_comp hμ,
    funext (lowPassWeight_mul_highPassWeight_eq_rangePassWeight M low high)]

/-- Realization of `dqftRangePassLeft` as `dqftLowPassLeft M μ high` composed with
`dqftHighPassLeft M μ low` whenever `μ ^ 2 = -1`. -/
theorem dqftLowPassLeft_dqftHighPassLeft_eq_rangePass {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLowPassLeft M μ high (dqftHighPassLeft M μ low f) =
      dqftRangePassLeft M μ low high f := by
  rw [dqftLowPassLeft_def, dqftHighPassLeft_def, dqftRangePassLeft_def, dqftFilterLeft_comp hμ,
    funext (lowPassWeight_mul_highPassWeight_eq_rangePassWeight M low high)]

/-- Realization of `dqftRangePassRight` as `dqftHighPassRight M μ low` composed with
`dqftLowPassRight M μ high` whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassRight_dqftLowPassRight_eq_rangePass {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassRight M μ low (dqftLowPassRight M μ high f) =
      dqftRangePassRight M μ low high f := by
  rw [dqftHighPassRight_def, dqftLowPassRight_def, dqftRangePassRight_def, dqftFilterRight_comp hμ]
  congr 1
  exact funext fun u ↦ by rw [mul_comm, lowPassWeight_mul_highPassWeight_eq_rangePassWeight]

/-- Realization of `dqftRangePassLeft` as `dqftHighPassLeft M μ low` composed with
`dqftLowPassLeft M μ high` whenever `μ ^ 2 = -1`. -/
theorem dqftHighPassLeft_dqftLowPassLeft_eq_rangePass {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (low high : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftHighPassLeft M μ low (dqftLowPassLeft M μ high f) =
      dqftRangePassLeft M μ low high f := by
  rw [dqftHighPassLeft_def, dqftLowPassLeft_def, dqftRangePassLeft_def, dqftFilterLeft_comp hμ]
  congr 1
  exact funext fun u ↦ by rw [mul_comm, lowPassWeight_mul_highPassWeight_eq_rangePassWeight]

/-- Exact `dualSqMag` Pythagorean conservation for right-sided low-pass and high-pass filters
whenever `μ ^ 2 = -1`. -/
theorem sum_dualSqMag_lowPass_add_highPass {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, dualSqMag (dqftLowPassRight M μ cutoff f x)) +
        (∑ x : Fin M, dualSqMag (dqftHighPassRight M μ cutoff f x)) =
      ∑ x : Fin M, dualSqMag (f x) := by
  rw [dqftLowPassRight_def, dqftHighPassRight_def, sum_dualSqMag_dqftFilterRight hμ,
    sum_dualSqMag_dqftFilterRight hμ, ← Finset.sum_add_distrib,
    ← sum_dualSqMag_dqftRight (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ) f]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← add_smul, sq, sq, lowPassWeight_mul_self, highPassWeight_mul_self,
    lowPassWeight_add_highPassWeight, one_smul]

/-- Exact `dualSqMag` Pythagorean conservation for left-sided low-pass and high-pass filters
whenever `μ ^ 2 = -1`. -/
theorem sum_dualSqMag_lowPassLeft_add_highPassLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (cutoff : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ x : Fin M, dualSqMag (dqftLowPassLeft M μ cutoff f x)) +
        (∑ x : Fin M, dualSqMag (dqftHighPassLeft M μ cutoff f x)) =
      ∑ x : Fin M, dualSqMag (f x) := by
  rw [dqftLowPassLeft_def, dqftHighPassLeft_def, sum_dualSqMag_dqftFilterLeft hμ,
    sum_dualSqMag_dqftFilterLeft hμ, ← Finset.sum_add_distrib,
    ← sum_dualSqMag_dqftLeft (isPureDualQuat_of_sq_eq_neg_one hμ)
      (isUnitDualQuat_of_sq_eq_neg_one hμ) f]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← add_smul, sq, sq, lowPassWeight_mul_self, highPassWeight_mul_self,
    lowPassWeight_add_highPassWeight, one_smul]

/-! ### 3. Discrete Circular Convolution and Simplex / Perplex Projections -/

/-- Modular index subtraction `(x - y) mod M` on `Fin M` without requiring `[NeZero M]`. -/
def finModSub {M : ℕ} (x y : Fin M) : Fin M :=
  ⟨(x.val + M - y.val) % M, Nat.mod_lt _ x.pos⟩

/-- Unfolding formula for `finModSub`. -/
theorem finModSub_def {M : ℕ} (x y : Fin M) :
    finModSub x y = ⟨(x.val + M - y.val) % M, Nat.mod_lt _ x.pos⟩ := by rfl

/-- Underlying natural-number value of `finModSub x y`. -/
@[simp, grind =]
theorem val_finModSub {M : ℕ} (x y : Fin M) :
    (finModSub x y).val = (x.val + M - y.val) % M := by rfl

private def finModAdd {M : ℕ} (y z : Fin M) : Fin M :=
  ⟨(y.val + z.val) % M, Nat.mod_lt _ y.pos⟩

private lemma finModSub_finModAdd {M : ℕ} (y z : Fin M) :
    finModSub (finModAdd y z) y = z := by
  apply Fin.ext
  dsimp only [finModSub, finModAdd]
  rcases lt_or_ge (y.val + z.val) M with h | h
  · rw [Nat.mod_eq_of_lt h, (by omega : y.val + z.val + M - y.val = z.val + M),
      Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : y.val + z.val - M < M),
      (by omega : y.val + z.val - M + M - y.val = z.val), Nat.mod_eq_of_lt z.isLt]

private lemma finModAdd_finModSub {M : ℕ} (x y : Fin M) :
    finModAdd y (finModSub x y) = x := by
  apply Fin.ext
  dsimp only [finModSub, finModAdd]
  rcases le_or_gt y.val x.val with h | h
  · rw [(by omega : x.val + M - y.val = (x.val - y.val) + M), Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x.val - y.val < M),
      (by omega : y.val + (x.val - y.val) = x.val), Nat.mod_eq_of_lt x.isLt]
  · rw [Nat.mod_eq_of_lt (by omega : x.val + M - y.val < M),
      (by omega : y.val + (x.val + M - y.val) = x.val + M),
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private def finModAddEquiv {M : ℕ} (y : Fin M) : Fin M ≃ Fin M where
  toFun := finModAdd y
  invFun x := finModSub x y
  left_inv := finModSub_finModAdd y
  right_inv x := finModAdd_finModSub x y

private lemma finModAdd_assoc {M : ℕ} (a b c : Fin M) :
    finModAdd (finModAdd a b) c = finModAdd a (finModAdd b c) := by
  apply Fin.ext
  simp only [finModAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma finModSub_finModAdd_right {M : ℕ} (x y v : Fin M) :
    finModSub x (finModAdd y v) = finModSub (finModSub x y) v := by
  apply (finModAddEquiv (finModAdd y v)).injective
  change finModAdd (finModAdd y v) (finModSub x (finModAdd y v)) =
    finModAdd (finModAdd y v) (finModSub (finModSub x y) v)
  rw [finModAdd_finModSub, finModAdd_assoc, finModAdd_finModSub, finModAdd_finModSub]

/-- Discrete circular convolution `(f ⊛ g)(x) = ∑ y, f y * g ((x - y) mod M)` of `M`-sample
dual-quaternion signals. -/
def circConv (M : ℕ) (f g : Fin M → DualNumber ℍ[ℝ]) (x : Fin M) : DualNumber ℍ[ℝ] :=
  ∑ y : Fin M, f y * g (finModSub x y)

/-- Function-level unfolding formula for `circConv`. -/
theorem circConv_def (M : ℕ) (f g : Fin M → DualNumber ℍ[ℝ]) :
    circConv M f g = fun x ↦ ∑ y : Fin M, f y * g (finModSub x y) := by rfl

/-- Pointwise evaluation formula for `circConv`. -/
theorem circConv_apply (M : ℕ) (f g : Fin M → DualNumber ℍ[ℝ]) (x : Fin M) :
    circConv M f g x = ∑ y : Fin M, f y * g (finModSub x y) := by rfl

/-- Left zero annihilation for `circConv`. -/
@[simp]
theorem circConv_zero_left (M : ℕ) (g : Fin M → DualNumber ℍ[ℝ]) : circConv M 0 g = 0 := by
  funext x; simp [circConv_apply]

/-- Right zero annihilation for `circConv`. -/
@[simp]
theorem circConv_zero_right (M : ℕ) (f : Fin M → DualNumber ℍ[ℝ]) : circConv M f 0 = 0 := by
  funext x; simp [circConv_apply]

/-- Left additivity of `circConv`. -/
theorem circConv_add_left (M : ℕ) (f₁ f₂ g : Fin M → DualNumber ℍ[ℝ]) :
    circConv M (f₁ + f₂) g = circConv M f₁ g + circConv M f₂ g := by
  funext x; simp only [circConv_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `circConv`. -/
theorem circConv_add_right (M : ℕ) (f g₁ g₂ : Fin M → DualNumber ℍ[ℝ]) :
    circConv M f (g₁ + g₂) = circConv M f g₁ + circConv M f g₂ := by
  funext x; simp only [circConv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left `ℝ`-homogeneity of `circConv`. -/
theorem circConv_smul_left (M : ℕ) (r : ℝ) (f g : Fin M → DualNumber ℍ[ℝ]) :
    circConv M (r • f) g = r • circConv M f g := by
  funext x; simp only [circConv_apply, Pi.smul_apply, Algebra.smul_mul_assoc, ← Finset.smul_sum]

/-- Right `ℝ`-homogeneity of `circConv`. -/
theorem circConv_smul_right (M : ℕ) (r : ℝ) (f g : Fin M → DualNumber ℍ[ℝ]) :
    circConv M f (r • g) = r • circConv M f g := by
  funext x; simp only [circConv_apply, Pi.smul_apply, Algebra.mul_smul_comm, ← Finset.smul_sum]

/-- Associativity of discrete circular convolution on `Fin M → DualNumber ℍ[ℝ]`. -/
theorem circConv_assoc (M : ℕ) (f g h : Fin M → DualNumber ℍ[ℝ]) :
    circConv M (circConv M f g) h = circConv M f (circConv M g h) := by
  funext x
  simp only [circConv_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← (finModAddEquiv y).sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (f y * g (finModSub (finModAdd y v) y)) * h (finModSub x (finModAdd y v)) =
    f y * (g v * h (finModSub (finModSub x y) v))
  rw [finModSub_finModAdd, finModSub_finModAdd_right, mul_assoc]

/-- `μ`-commuting (simplex) projection `(1/2) • (q - μ * q * μ)` on `DualNumber ℍ[ℝ]`. -/
def simplexPart (μ q : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] :=
  (1 / 2 : ℝ) • (q - μ * q * μ)

/-- `μ`-anticommuting (perplex) projection `(1/2) • (q + μ * q * μ)` on `DualNumber ℍ[ℝ]`. -/
def perplexPart (μ q : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] :=
  (1 / 2 : ℝ) • (q + μ * q * μ)

/-- Unfolding formula for `simplexPart`. -/
theorem simplexPart_def (μ q : DualNumber ℍ[ℝ]) :
    simplexPart μ q = (1 / 2 : ℝ) • (q - μ * q * μ) := by rfl

/-- Unfolding formula for `perplexPart`. -/
theorem perplexPart_def (μ q : DualNumber ℍ[ℝ]) :
    perplexPart μ q = (1 / 2 : ℝ) • (q + μ * q * μ) := by rfl

/-- Decomposition `simplexPart μ q + perplexPart μ q = q` for all `μ, q : DualNumber ℍ[ℝ]`. -/
theorem simplexPart_add_perplexPart (μ q : DualNumber ℍ[ℝ]) :
    simplexPart μ q + perplexPart μ q = q := by
  rw [simplexPart_def, perplexPart_def, ← smul_add]
  have hsum : (q - μ * q * μ) + (q + μ * q * μ) = (2 : ℝ) • q := by rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

/-- Whenever `μ ^ 2 = -1`, `simplexPart μ q` commutes with `μ`. -/
theorem commute_simplexPart {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (q : DualNumber ℍ[ℝ]) :
    Commute (simplexPart μ q) μ := by
  have hμ_mul : μ * μ = -1 := by simpa [sq] using hμ
  rw [commute_iff_eq, simplexPart_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  calc
    (q - μ * q * μ) * μ = q * μ - μ * q * (μ * μ) := by simp only [sub_mul, mul_assoc]
    _ = q * μ + μ * q := by rw [hμ_mul, mul_neg, mul_one, sub_neg_eq_add]
    _ = μ * q + q * μ := add_comm _ _
    _ = μ * q - (μ * μ) * q * μ := by rw [hμ_mul, neg_mul, one_mul, neg_mul, sub_neg_eq_add]
    _ = μ * (q - μ * q * μ) := by simp only [mul_sub, mul_assoc]

/-- Whenever `μ ^ 2 = -1`, `perplexPart μ q` anticommutes with `μ`. -/
theorem perplexPart_mul_axis {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (q : DualNumber ℍ[ℝ]) :
    perplexPart μ q * μ = -(μ * perplexPart μ q) := by
  have hμ_mul : μ * μ = -1 := by simpa [sq] using hμ
  rw [perplexPart_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg]
  congr 1
  calc
    (q + μ * q * μ) * μ = q * μ + μ * q * (μ * μ) := by simp only [add_mul, mul_assoc]
    _ = q * μ - μ * q := by rw [hμ_mul, mul_neg, mul_one, ← sub_eq_add_neg]
    _ = -(μ * q - q * μ) := by abel
    _ = -(μ * q + (μ * μ) * q * μ) := by rw [hμ_mul, neg_mul, one_mul, neg_mul, ← sub_eq_add_neg]
    _ = -(μ * (q + μ * q * μ)) := by simp only [mul_add, mul_assoc]

/-- Whenever `μ ^ 2 = -1`, `simplexPart μ q = q` if and only if `q` commutes with `μ`. -/
theorem simplexPart_eq_self_iff_commute {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (q : DualNumber ℍ[ℝ]) :
    simplexPart μ q = q ↔ Commute q μ := by
  refine ⟨fun h ↦ h ▸ commute_simplexPart hμ q, fun hcomm ↦ ?_⟩
  have hμ_mul : μ * μ = -1 := by simpa [sq] using hμ
  have hconj : μ * q * μ = -q := by rw [← hcomm.eq, mul_assoc, hμ_mul, mul_neg, mul_one]
  rw [simplexPart_def, hconj, sub_neg_eq_add, ← two_smul ℝ q, smul_smul]
  norm_num

/-- Whenever `μ ^ 2 = -1`, `perplexPart μ q = 0` if and only if `q` commutes with `μ`. -/
theorem perplexPart_eq_zero_iff_commute {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (q : DualNumber ℍ[ℝ]) :
    perplexPart μ q = 0 ↔ Commute q μ := by
  rw [← simplexPart_eq_self_iff_commute hμ q]
  have hadd := simplexPart_add_perplexPart μ q
  refine ⟨fun hp0 ↦ by rwa [hp0, add_zero] at hadd, fun hs ↦ ?_⟩
  rw [hs] at hadd
  exact add_left_cancel (hadd.trans (add_zero q).symm)

/-- Whenever `μ ^ 2 = -1`, `simplexPart μ q` commutes with `NormedSpace.exp (θ • μ)` for every
real angle `θ`. -/
theorem simplexPart_mul_exp {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (q : DualNumber ℍ[ℝ])
    (θ : ℝ) :
    simplexPart μ q * NormedSpace.exp (θ • μ) = NormedSpace.exp (θ • μ) * simplexPart μ q := by
  rw [exp_smul_of_sq_eq_neg_one hμ θ, mul_add, add_mul,
    ← Algebra.commutes (Real.cos θ) (simplexPart μ q), Algebra.mul_smul_comm,
    (commute_simplexPart hμ q).eq, Algebra.smul_mul_assoc]

/-- Whenever `μ ^ 2 = -1`, passing `perplexPart μ q` across `NormedSpace.exp (θ • μ)` negates the
phase `θ`. -/
theorem perplexPart_mul_exp {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (q : DualNumber ℍ[ℝ])
    (θ : ℝ) :
    perplexPart μ q * NormedSpace.exp (θ • μ) =
      NormedSpace.exp ((-θ) • μ) * perplexPart μ q := by
  rw [exp_smul_of_sq_eq_neg_one hμ θ, exp_smul_of_sq_eq_neg_one hμ (-θ), Real.cos_neg,
    Real.sin_neg, mul_add, add_mul, ← Algebra.commutes (Real.cos θ) (perplexPart μ q),
    Algebra.mul_smul_comm, perplexPart_mul_axis hμ q, smul_neg, ← neg_smul,
    Algebra.smul_mul_assoc]

/-! ### 4. Non-Commutative DQFT Convolution Theorems and Counterexamples -/

private lemma dqftKernel_add_natMul_of_sq_eq_neg_one {M : ℕ} (hM : M ≠ 0) {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (k : ℤ) (n : ℕ) :
    dqftKernel M μ (k + (n : ℤ) * (M : ℤ)) = dqftKernel M μ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : k + ((n + 1 : ℕ) : ℤ) * (M : ℤ) = (k + (n : ℤ) * (M : ℤ)) + (M : ℤ) := by
      push_cast; ring
    rw [hstep, dqftKernel_add_natCast_of_sq_eq_neg_one hM hμ, ih]

private lemma dqftKernel_neg_finModAdd_mul {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (y z t : Fin M) :
    dqftKernel M μ (-(((finModAdd y z).val * t.val : ℕ) : ℤ)) =
      dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
        dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) := by
  have hM : M ≠ 0 := y.pos.ne'
  have hdiv : (y.val + z.val) % M + M * ((y.val + z.val) / M) = y.val + z.val :=
    Nat.mod_add_div (y.val + z.val) M
  have hmul :
      ((finModAdd y z).val * t.val : ℕ) + (t.val * ((y.val + z.val) / M)) * M =
        (y.val + z.val) * t.val := by
    dsimp only [finModAdd]
    calc
      ((y.val + z.val) % M) * t.val + (t.val * ((y.val + z.val) / M)) * M =
          ((y.val + z.val) % M + M * ((y.val + z.val) / M)) * t.val := by ring
      _ = (y.val + z.val) * t.val := by rw [hdiv]
  have hz :
      -(((finModAdd y z).val * t.val : ℕ) : ℤ) =
        -(((y.val + z.val) * t.val : ℕ) : ℤ) +
          ((t.val * ((y.val + z.val) / M) : ℕ) : ℤ) * (M : ℤ) := by
    have hcast :
        (((finModAdd y z).val * t.val : ℕ) : ℤ) +
            ((t.val * ((y.val + z.val) / M) : ℕ) : ℤ) * (M : ℤ) =
          (((y.val + z.val) * t.val : ℕ) : ℤ) := by exact_mod_cast hmul
    linarith
  have hsplit :
      -(((y.val + z.val) * t.val : ℕ) : ℤ) =
        -((y.val * t.val : ℕ) : ℤ) + -((z.val * t.val : ℕ) : ℤ) := by push_cast; ring
  rw [hz, dqftKernel_add_natMul_of_sq_eq_neg_one hM hμ, hsplit,
    dqftKernel_add_of_sq_eq_neg_one hμ]

private lemma simplexPart_mul_dqftKernel {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (q : DualNumber ℍ[ℝ]) (k : ℤ) :
    simplexPart μ q * dqftKernel M μ k = dqftKernel M μ k * simplexPart μ q := by
  rw [dqftKernel_def, simplexPart_mul_exp hμ]

private lemma perplexPart_mul_dqftKernel {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (q : DualNumber ℍ[ℝ]) (k : ℤ) :
    perplexPart μ q * dqftKernel M μ k = dqftKernel M μ (-k) * perplexPart μ q := by
  rw [dqftKernel_def, dqftKernel_def, perplexPart_mul_exp hμ]
  congr 3
  push_cast
  ring

private lemma dqftKernel_mul_perplexPart {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (q : DualNumber ℍ[ℝ]) (k : ℤ) :
    dqftKernel M μ k * perplexPart μ q = perplexPart μ q * dqftKernel M μ (-k) := by
  have h := (perplexPart_mul_dqftKernel (M := M) hμ q (-k)).symm
  rwa [neg_neg] at h

/-- Exact non-commutative Pei–Ding–Chang convolution theorem for `dqftRight`: for any `M : ℕ`
and `μ ^ 2 = -1`, the right-sided DQFT of `circConv M f g` decomposes via `simplexPart μ` and
`perplexPart μ` of `g`. -/
theorem dqftRight_circConv {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f g : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftRight M μ (circConv M f g) t =
      Real.sqrt (M : ℝ) •
        (dqftRight M μ f t * dqftRight M μ (fun z ↦ simplexPart μ (g z)) t +
          idqftRight M μ f t * dqftRight M μ (fun z ↦ perplexPart μ (g z)) t) := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact Fin.elim0 t
  · have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))
    have hscalar :
        Real.sqrt (M : ℝ) * ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) =
          1 / Real.sqrt (M : ℝ) := by field_simp [hsqrt_ne]
    rw [dqftRight_eq_sum_dqftKernel, dqftRight_eq_sum_dqftKernel M μ f,
      dqftRight_eq_sum_dqftKernel M μ (fun z ↦ simplexPart μ (g z)),
      idqftRight_eq_sum_dqftKernel M μ f,
      dqftRight_eq_sum_dqftKernel M μ (fun z ↦ perplexPart μ (g z)),
      smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, smul_smul, hscalar]
    congr 1
    simp only [circConv_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hreindex :
        (∑ y : Fin M, ∑ x : Fin M,
          (f y * g (finModSub x y)) * dqftKernel M μ (-((x.val * t.val : ℕ) : ℤ))) =
        ∑ y : Fin M, ∑ z : Fin M,
          ((f y * simplexPart μ (g z)) *
              (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
                dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) +
            (f y * perplexPart μ (g z)) *
              (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
                dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)))) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← (finModAddEquiv y).sum_comp]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change (f y * g (finModSub (finModAdd y z) y)) *
          dqftKernel M μ (-(((finModAdd y z).val * t.val : ℕ) : ℤ)) = _
      conv_lhs =>
        rw [finModSub_finModAdd, dqftKernel_neg_finModAdd_mul hμ y z t,
          ← simplexPart_add_perplexPart μ (g z), mul_add, add_mul]
    rw [hreindex]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      calc
        (f y * simplexPart μ (g z)) *
            (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
              dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) =
          f y * (simplexPart μ (g z) * dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ))) *
            dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) := by simp only [mul_assoc]
        _ = (f y * dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ))) *
              (simplexPart μ (g z) * dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) := by
          rw [simplexPart_mul_dqftKernel hμ]; simp only [mul_assoc]
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      calc
        (f y * perplexPart μ (g z)) *
            (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
              dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) =
          f y * (perplexPart μ (g z) * dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ))) *
            dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) := by simp only [mul_assoc]
        _ = (f y * dqftKernel M μ ((y.val * t.val : ℕ) : ℤ)) *
              (perplexPart μ (g z) * dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) := by
          rw [perplexPart_mul_dqftKernel hμ, neg_neg]; simp only [mul_assoc]

/-- Exact non-commutative Pei–Ding–Chang convolution theorem for `dqftLeft`: for any `M : ℕ`
and `μ ^ 2 = -1`, the left-sided DQFT of `circConv M f g` decomposes via `simplexPart μ` and
`perplexPart μ` of `f`. -/
theorem dqftLeft_circConv {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f g : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftLeft M μ (circConv M f g) t =
      Real.sqrt (M : ℝ) •
        (dqftLeft M μ (fun y ↦ simplexPart μ (f y)) t * dqftLeft M μ g t +
          dqftLeft M μ (fun y ↦ perplexPart μ (f y)) t * idqftLeft M μ g t) := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact Fin.elim0 t
  · have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))
    have hscalar :
        Real.sqrt (M : ℝ) * ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) =
          1 / Real.sqrt (M : ℝ) := by field_simp [hsqrt_ne]
    rw [dqftLeft_eq_sum_dqftKernel, dqftLeft_eq_sum_dqftKernel M μ (fun y ↦ simplexPart μ (f y)),
      dqftLeft_eq_sum_dqftKernel M μ g,
      dqftLeft_eq_sum_dqftKernel M μ (fun y ↦ perplexPart μ (f y)),
      idqftLeft_eq_sum_dqftKernel M μ g, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add,
      smul_smul, hscalar]
    congr 1
    simp only [circConv_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hreindex :
        (∑ y : Fin M, ∑ x : Fin M,
          dqftKernel M μ (-((x.val * t.val : ℕ) : ℤ)) * (f y * g (finModSub x y))) =
        ∑ y : Fin M, ∑ z : Fin M,
          ((dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
              dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) *
            (simplexPart μ (f y) * g z) +
          (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
              dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) *
            (perplexPart μ (f y) * g z)) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← (finModAddEquiv y).sum_comp]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change dqftKernel M μ (-(((finModAdd y z).val * t.val : ℕ) : ℤ)) *
          (f y * g (finModSub (finModAdd y z) y)) = _
      conv_lhs =>
        rw [finModSub_finModAdd, dqftKernel_neg_finModAdd_mul hμ y z t,
          ← simplexPart_add_perplexPart μ (f y), add_mul, mul_add]
    rw [hreindex]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      calc
        (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
            dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) * (simplexPart μ (f y) * g z) =
          dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
            (dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) * simplexPart μ (f y)) * g z := by
          simp only [mul_assoc]
        _ = (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) * simplexPart μ (f y)) *
              (dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) * g z) := by
          rw [← simplexPart_mul_dqftKernel hμ]; simp only [mul_assoc]
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      calc
        (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
            dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ))) * (perplexPart μ (f y) * g z) =
          dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) *
            (dqftKernel M μ (-((z.val * t.val : ℕ) : ℤ)) * perplexPart μ (f y)) * g z := by
          simp only [mul_assoc]
        _ = (dqftKernel M μ (-((y.val * t.val : ℕ) : ℤ)) * perplexPart μ (f y)) *
              (dqftKernel M μ ((z.val * t.val : ℕ) : ℤ) * g z) := by
          rw [dqftKernel_mul_perplexPart hμ, neg_neg]; simp only [mul_assoc]

/-- Commuting-kernel right-sided DQFT convolution-product theorem: whenever `μ ^ 2 = -1` and
every sample `g z` commutes with `μ`, `dqftRight M μ (circConv M f g) t` reduces to the scaled
pointwise product `√M • (dqftRight M μ f t * dqftRight M μ g t)`. -/
theorem dqftRight_circConv_of_commute {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f g : Fin M → DualNumber ℍ[ℝ]) (hg : ∀ z, Commute (g z) μ) (t : Fin M) :
    dqftRight M μ (circConv M f g) t =
      Real.sqrt (M : ℝ) • (dqftRight M μ f t * dqftRight M μ g t) := by
  have hs : (fun z ↦ simplexPart μ (g z)) = g :=
    funext fun z ↦ (simplexPart_eq_self_iff_commute hμ (g z)).mpr (hg z)
  have hp : (fun z ↦ perplexPart μ (g z)) = 0 :=
    funext fun z ↦ (perplexPart_eq_zero_iff_commute hμ (g z)).mpr (hg z)
  rw [dqftRight_circConv hμ, hs, hp, dqftRight_zero, Pi.zero_apply, mul_zero, add_zero]

/-- Commuting-kernel left-sided DQFT convolution-product theorem: whenever `μ ^ 2 = -1` and
every sample `f y` commutes with `μ`, `dqftLeft M μ (circConv M f g) t` reduces to the scaled
pointwise product `√M • (dqftLeft M μ f t * dqftLeft M μ g t)`. -/
theorem dqftLeft_circConv_of_commute {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f g : Fin M → DualNumber ℍ[ℝ]) (hf : ∀ y, Commute (f y) μ) (t : Fin M) :
    dqftLeft M μ (circConv M f g) t =
      Real.sqrt (M : ℝ) • (dqftLeft M μ f t * dqftLeft M μ g t) := by
  have hs : (fun y ↦ simplexPart μ (f y)) = f :=
    funext fun y ↦ (simplexPart_eq_self_iff_commute hμ (f y)).mpr (hf y)
  have hp : (fun y ↦ perplexPart μ (f y)) = 0 :=
    funext fun y ↦ (perplexPart_eq_zero_iff_commute hμ (f y)).mpr (hf y)
  rw [dqftLeft_circConv hμ, hs, hp, dqftLeft_zero, Pi.zero_apply, zero_mul, add_zero]

/-- Spatial impulse response `(1 / √M) • idqftRight M μ (u ↦ algebraMap ℝ _ (w u))` associated
with a real spectral weight `w : Fin M → ℝ`. -/
def filterImpulseRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (x : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) • idqftRight M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) x

/-- Left-sided spatial impulse response `(1 / √M) • idqftLeft M μ (u ↦ algebraMap ℝ _ (w u))`
associated with a real spectral weight `w : Fin M → ℝ`. -/
def filterImpulseLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (x : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) • idqftLeft M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) x

/-- Function-level unfolding formula for `filterImpulseRight`. -/
theorem filterImpulseRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) :
    filterImpulseRight M μ w =
      (1 / Real.sqrt (M : ℝ)) •
        idqftRight M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) := by rfl

/-- Pointwise evaluation formula for `filterImpulseRight`. -/
theorem filterImpulseRight_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (x : Fin M) :
    filterImpulseRight M μ w x =
      (1 / Real.sqrt (M : ℝ)) •
        idqftRight M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) x := by rfl

/-- Function-level unfolding formula for `filterImpulseLeft`. -/
theorem filterImpulseLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) :
    filterImpulseLeft M μ w =
      (1 / Real.sqrt (M : ℝ)) •
        idqftLeft M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) := by rfl

/-- Pointwise evaluation formula for `filterImpulseLeft`. -/
theorem filterImpulseLeft_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) (x : Fin M) :
    filterImpulseLeft M μ w x =
      (1 / Real.sqrt (M : ℝ)) •
        idqftLeft M μ (fun u ↦ algebraMap ℝ (DualNumber ℍ[ℝ]) (w u)) x := by rfl

/-- Coincidence of `filterImpulseRight` and `filterImpulseLeft` for real spectral weights. -/
theorem filterImpulseRight_eq_filterImpulseLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (w : Fin M → ℝ) :
    filterImpulseRight M μ w = filterImpulseLeft M μ w := by
  funext x
  rw [filterImpulseRight_apply, filterImpulseLeft_apply, idqftRight_apply, idqftLeft_apply]
  congr 2
  exact Finset.sum_congr rfl fun u _ ↦ Algebra.commutes (w u) _

/-- Whenever `μ ^ 2 = -1`, every sample of `filterImpulseRight M μ w` lies in the commutative
slice `ℝ[μ]` and therefore commutes with `μ`. -/
theorem commute_filterImpulseRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) :
    ∀ z, Commute (filterImpulseRight M μ w z) μ := by
  intro z
  rw [filterImpulseRight_apply, idqftRight_apply]
  refine (Commute.sum_left Finset.univ _ _ fun u _ ↦ ?_).smul_left _ |>.smul_left _
  rw [exp_smul_of_sq_eq_neg_one hμ]
  exact ((commute_iff_eq _ _).mpr (Algebra.commutes (w u) μ)).mul_left
    (((commute_iff_eq _ _).mpr (Algebra.commutes (Real.cos _) μ)).add_left
      ((Commute.refl μ).smul_left _))

/-- Whenever `μ ^ 2 = -1`, every sample of `filterImpulseLeft M μ w` commutes with `μ`. -/
theorem commute_filterImpulseLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) :
    ∀ z, Commute (filterImpulseLeft M μ w z) μ := by
  intro z
  rw [← filterImpulseRight_eq_filterImpulseLeft]
  exact commute_filterImpulseRight hμ w z

/-- Spatial realization of `dqftFilterRight`: whenever `μ ^ 2 = -1`, spectral multiplication by a
real weight `w` equals circular convolution `circConv M f (filterImpulseRight M μ w)`. -/
theorem dqftFilterRight_eq_circConv {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterRight M μ w f = circConv M f (filterImpulseRight M μ w) := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact funext fun x ↦ Fin.elim0 x
  · have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))
    have hspec :
        dqftRight M μ (dqftFilterRight M μ w f) =
          dqftRight M μ (circConv M f (filterImpulseRight M μ w)) := by
      funext u
      rw [dqftRight_dqftFilterRight hμ,
        dqftRight_circConv_of_commute hμ f (filterImpulseRight M μ w)
          (commute_filterImpulseRight hμ w) u,
        filterImpulseRight_def, dqftRight_smul, dqftRight_idqftRight hμ, Pi.smul_apply,
        Algebra.mul_smul_comm, smul_smul, mul_one_div_cancel hsqrt_ne, one_smul,
        ← Algebra.commutes (w u), ← Algebra.smul_def]
    calc
      dqftFilterRight M μ w f =
          idqftRight M μ (dqftRight M μ (dqftFilterRight M μ w f)) :=
        (idqftRight_dqftRight hμ _).symm
      _ = idqftRight M μ (dqftRight M μ (circConv M f (filterImpulseRight M μ w))) := by
        rw [hspec]
      _ = circConv M f (filterImpulseRight M μ w) := idqftRight_dqftRight hμ _

/-- Spatial realization of `dqftFilterLeft`: whenever `μ ^ 2 = -1`, left-sided spectral
multiplication by a real weight `w` equals circular convolution
`circConv M (filterImpulseLeft M μ w) f`. -/
theorem dqftFilterLeft_eq_circConv {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (w : Fin M → ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftFilterLeft M μ w f = circConv M (filterImpulseLeft M μ w) f := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact funext fun x ↦ Fin.elim0 x
  · have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))
    have hspec :
        dqftLeft M μ (dqftFilterLeft M μ w f) =
          dqftLeft M μ (circConv M (filterImpulseLeft M μ w) f) := by
      funext u
      rw [dqftLeft_dqftFilterLeft hμ,
        dqftLeft_circConv_of_commute hμ (filterImpulseLeft M μ w) f
          (commute_filterImpulseLeft hμ w) u,
        filterImpulseLeft_def, dqftLeft_smul, dqftLeft_idqftLeft hμ, Pi.smul_apply,
        Algebra.smul_mul_assoc, smul_smul, mul_one_div_cancel hsqrt_ne, one_smul,
        Algebra.smul_def]
    calc
      dqftFilterLeft M μ w f =
          idqftLeft M μ (dqftLeft M μ (dqftFilterLeft M μ w f)) :=
        (idqftLeft_dqftLeft hμ _).symm
      _ = idqftLeft M μ (dqftLeft M μ (circConv M (filterImpulseLeft M μ w) f)) := by
        rw [hspec]
      _ = circConv M (filterImpulseLeft M μ w) f := idqftLeft_dqftLeft hμ _

private lemma sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  rw [(by norm_num : (4 : ℝ) = 2 ^ 2), Real.sqrt_sq (by positivity)]

private lemma dqftKernel_four_neg_one :
    dqftKernel 4 canonicalDualAxis (-1) = -canonicalDualAxis := by
  rw [dqftKernel_def]
  have hang : (2 * Real.pi * ((-1 : ℤ) : ℝ)) / ((4 : ℕ) : ℝ) = -(Real.pi / 2) := by
    norm_num; ring
  rw [hang, exp_smul_of_sq_eq_neg_one canonicalDualAxis_sq, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma dqftKernel_four_neg_two : dqftKernel 4 canonicalDualAxis (-2) = -1 := by
  rw [(by decide : (-2 : ℤ) = -1 + -1), dqftKernel_add_of_sq_eq_neg_one canonicalDualAxis_sq,
    dqftKernel_four_neg_one, neg_mul_neg, ← sq, canonicalDualAxis_sq]

private lemma dqftKernel_four_neg_three :
    dqftKernel 4 canonicalDualAxis (-3) = canonicalDualAxis := by
  rw [(by decide : (-3 : ℤ) = -2 + -1), dqftKernel_add_of_sq_eq_neg_one canonicalDualAxis_sq,
    dqftKernel_four_neg_two, dqftKernel_four_neg_one, neg_one_mul, neg_neg]

private lemma dqftKernel_four_neg_four : dqftKernel 4 canonicalDualAxis (-4) = 1 := by
  rw [(by decide : (-4 : ℤ) = -2 + -2), dqftKernel_add_of_sq_eq_neg_one canonicalDualAxis_sq,
    dqftKernel_four_neg_two, neg_one_mul, neg_neg]

private lemma dqftKernel_four_neg_six : dqftKernel 4 canonicalDualAxis (-6) = -1 := by
  rw [(by decide : (-6 : ℤ) = -4 + -2), dqftKernel_add_of_sq_eq_neg_one canonicalDualAxis_sq,
    dqftKernel_four_neg_four, dqftKernel_four_neg_two, one_mul]

/-- Explicit impulse counterexample on `M = 4` along `canonicalDualAxis = i + ε j` showing that
`dqftRight 4 canonicalDualAxis (circConv 4 f g) 1` differs from both `√4 • (F 1 * G 1)` and
`F 1 * G 1`. -/
theorem dqftRight_canonicalDualAxis_circConv_ne_mul :
    let f : Fin 4 → DualNumber ℍ[ℝ] := fun x ↦ if x = 1 then 1 else 0
    let g : Fin 4 → DualNumber ℍ[ℝ] :=
      fun x ↦ if x = 0 then TrivSqZeroExt.inl Quaternion.quatJ else 0
    dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
        Real.sqrt 4 •
          (dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1) ∧
      dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
        dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1 := by
  intro f g
  have hconv : circConv 4 f g =
      fun x : Fin 4 ↦ if x = 1 then TrivSqZeroExt.inl Quaternion.quatJ else 0 := by
    funext x; rw [circConv_apply, Fin.sum_univ_four]; fin_cases x <;> simp [f, g, finModSub]
  have hF1 : dqftRight 4 canonicalDualAxis f 1 = -(1 / 2 : ℝ) • canonicalDualAxis := by
    rw [dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [f, dqftKernel_four_neg_one]
  have hG1 : dqftRight 4 canonicalDualAxis g 1 =
      (1 / 2 : ℝ) • TrivSqZeroExt.inl Quaternion.quatJ := by
    rw [dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [g]
  have hC1 : dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 =
      -(1 / 2 : ℝ) • (TrivSqZeroExt.inl Quaternion.quatJ * canonicalDualAxis) := by
    rw [hconv, dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [dqftKernel_four_neg_one]
  constructor <;> intro heq
  · rw [hC1, hF1, hG1, sqrt_four_eq_two] at heq
    have himK := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imK) heq
    simp at himK; norm_num at himK
  · rw [hC1, hF1, hG1] at heq
    have himK := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imK) heq
    simp at himK; norm_num at himK

/-- Existential witness on `M = 4` along `canonicalDualAxis` showing failure of both scaled and
unscaled frequency-product formulas for `dqftRight` of circular convolution. -/
theorem exists_signals_dqftRight_circConv_ne_mul :
    ∃ f g : Fin 4 → DualNumber ℍ[ℝ],
      dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
          Real.sqrt 4 •
            (dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1) ∧
        dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
          dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1 :=
  ⟨_, _, dqftRight_canonicalDualAxis_circConv_ne_mul⟩

/-- Explicit impulse counterexample on `M = 4` along `canonicalDualAxis = i + ε j` showing that
`dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1` differs from both `√4 • (F 1 * G 1)` and
`F 1 * G 1`. -/
theorem dqftLeft_canonicalDualAxis_circConv_ne_mul :
    let f : Fin 4 → DualNumber ℍ[ℝ] :=
      fun x ↦ if x = 0 then TrivSqZeroExt.inl Quaternion.quatJ else 0
    let g : Fin 4 → DualNumber ℍ[ℝ] := fun x ↦ if x = 1 then 1 else 0
    dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1 ≠
        Real.sqrt 4 •
          (dqftLeft 4 canonicalDualAxis f 1 * dqftLeft 4 canonicalDualAxis g 1) ∧
      dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1 ≠
        dqftLeft 4 canonicalDualAxis f 1 * dqftLeft 4 canonicalDualAxis g 1 := by
  intro f g
  have hconv : circConv 4 f g =
      fun x : Fin 4 ↦ if x = 1 then TrivSqZeroExt.inl Quaternion.quatJ else 0 := by
    funext x; rw [circConv_apply, Fin.sum_univ_four]; fin_cases x <;> simp [f, g, finModSub]
  have hF1 : dqftLeft 4 canonicalDualAxis f 1 =
      (1 / 2 : ℝ) • TrivSqZeroExt.inl Quaternion.quatJ := by
    rw [dqftLeft_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [f]
  have hG1 : dqftLeft 4 canonicalDualAxis g 1 = -(1 / 2 : ℝ) • canonicalDualAxis := by
    rw [dqftLeft_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [g, dqftKernel_four_neg_one]
  have hC1 : dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1 =
      -(1 / 2 : ℝ) • (canonicalDualAxis * TrivSqZeroExt.inl Quaternion.quatJ) := by
    rw [hconv, dqftLeft_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp [dqftKernel_four_neg_one]
  constructor <;> intro heq
  · rw [hC1, hF1, hG1, sqrt_four_eq_two] at heq
    have himK := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imK) heq
    simp at himK; norm_num at himK
  · rw [hC1, hF1, hG1] at heq
    have himK := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imK) heq
    simp at himK; norm_num at himK

/-- Existential witness on `M = 4` along `canonicalDualAxis` showing failure of both scaled and
unscaled frequency-product formulas for `dqftLeft` of circular convolution. -/
theorem exists_signals_dqftLeft_circConv_ne_mul :
    ∃ f g : Fin 4 → DualNumber ℍ[ℝ],
      dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1 ≠
          Real.sqrt 4 •
            (dqftLeft 4 canonicalDualAxis f 1 * dqftLeft 4 canonicalDualAxis g 1) ∧
        dqftLeft 4 canonicalDualAxis (circConv 4 f g) 1 ≠
          dqftLeft 4 canonicalDualAxis f 1 * dqftLeft 4 canonicalDualAxis g 1 :=
  ⟨_, _, dqftLeft_canonicalDualAxis_circConv_ne_mul⟩

/-- Unit-dual-quaternion rigid-motion witness on `M = 4` along `canonicalDualAxis` showing that
even when every sample of `f` and `g` satisfies `IsUnitDualQuat`, `dqftRight` of `circConv 4 f g`
differs from both `√4 • (F 1 * G 1)` and `F 1 * G 1`. -/
theorem exists_unitSignals_dqftRight_circConv_ne_mul :
    ∃ f g : Fin 4 → DualNumber ℍ[ℝ],
      (∀ x, IsUnitDualQuat (f x)) ∧ (∀ x, IsUnitDualQuat (g x)) ∧
        dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
            Real.sqrt 4 •
              (dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1) ∧
          dqftRight 4 canonicalDualAxis (circConv 4 f g) 1 ≠
            dqftRight 4 canonicalDualAxis f 1 * dqftRight 4 canonicalDualAxis g 1 := by
  let f : Fin 4 → DualNumber ℍ[ℝ] := fun x ↦ rigidDualQuat (![1, 1, 1, -1] x) 0
  let g : Fin 4 → DualNumber ℍ[ℝ] :=
    fun x ↦ rigidDualQuat (![Quaternion.quatK, 1, -Quaternion.quatK, 1] x) 0
  refine ⟨f, g, fun x ↦ by fin_cases x <;> exact isUnitDualQuat_rigidDualQuat (by simp) 0,
    fun x ↦ by fin_cases x <;> exact isUnitDualQuat_rigidDualQuat (by simp) 0, ?_⟩
  have hF1_im : (dqftRight 4 canonicalDualAxis f 1).fst = -Quaternion.quatI := by
    rw [dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    ext <;> simp [f, dqftKernel_four_neg_one, dqftKernel_four_neg_two,
      dqftKernel_four_neg_three]; ring
  have hG1_im : (dqftRight 4 canonicalDualAxis g 1).fst = Quaternion.quatK := by
    rw [dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    ext <;> simp [g, dqftKernel_four_neg_one, dqftKernel_four_neg_two,
      dqftKernel_four_neg_three]; ring
  have hC1_imJ : (dqftRight 4 canonicalDualAxis (circConv 4 f g) 1).fst.imJ = -2 := by
    rw [dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat, sqrt_four_eq_two]
    simp only [circConv_apply, Fin.sum_univ_four]
    simp [f, g, finModSub, dqftKernel_four_neg_one, dqftKernel_four_neg_two,
      dqftKernel_four_neg_three]
    norm_num
  constructor <;> intro heq
  · have himJ := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imJ) heq
    rw [hC1_imJ] at himJ
    simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, hF1_im, hG1_im,
      sqrt_four_eq_two] at himJ
    simp at himJ; norm_num at himJ
  · have himJ := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imJ) heq
    rw [hC1_imJ] at himJ
    simp only [TrivSqZeroExt.fst_mul, hF1_im, hG1_im] at himJ
    simp at himJ; norm_num at himJ

/-! ### 5. Joint Intended-Domain Synthesis on 3D Rigid-Motion Trajectories -/

/-- Explicit 4-sample 3D rigid-motion trajectory in `DualNumber ℍ[ℝ]` combining four distinct unit
rotations `1, i, j, k` with non-zero 3D translations `(1, 0, 0)`, `(0, 2, 0)`, `(0, 0, 1)`, and
`0`. -/
def rigidMotionSample (x : Fin 4) : DualNumber ℍ[ℝ] :=
  ![rigidDualQuat 1 (WithLp.toLp 2 ![1, 0, 0]),
    rigidDualQuat Quaternion.quatI (WithLp.toLp 2 ![0, 2, 0]),
    rigidDualQuat Quaternion.quatJ (WithLp.toLp 2 ![0, 0, 1]),
    rigidDualQuat Quaternion.quatK 0] x

/-- Unfolding formula for `rigidMotionSample`. -/
theorem rigidMotionSample_def (x : Fin 4) :
    rigidMotionSample x =
      ![rigidDualQuat 1 (WithLp.toLp 2 ![1, 0, 0]),
        rigidDualQuat Quaternion.quatI (WithLp.toLp 2 ![0, 2, 0]),
        rigidDualQuat Quaternion.quatJ (WithLp.toLp 2 ![0, 0, 1]),
        rigidDualQuat Quaternion.quatK 0] x := by rfl

/-- Every sample of `rigidMotionSample` is a unit dual quaternion. -/
theorem isUnitDualQuat_rigidMotionSample (x : Fin 4) :
    IsUnitDualQuat (rigidMotionSample x) := by
  rw [rigidMotionSample_def]
  fin_cases x
  · exact isUnitDualQuat_rigidDualQuat norm_one _
  · exact isUnitDualQuat_rigidDualQuat Quaternion.norm_quatI _
  · exact isUnitDualQuat_rigidDualQuat Quaternion.norm_quatJ _
  · exact isUnitDualQuat_rigidDualQuat Quaternion.norm_quatK _

/-- Joint intended-domain synthesis theorem simultaneously verifying non-degenerate screw-axis
properties of `canonicalDualAxis`, unit-dual-quaternion kinematics with non-zero translation on
`rigidMotionSample`, two-sided DQFT inversion, `dualSqMag` Parseval conservation, non-trivial
low-pass and high-pass decomposition, and spatial circular-convolution realization. -/
theorem intendedDomain_dqft_filtering_synthesis :
    (IsPureDualQuat canonicalDualAxis ∧ IsUnitDualQuat canonicalDualAxis ∧
      canonicalDualAxis.fst ≠ 0 ∧ canonicalDualAxis.snd ≠ 0 ∧ canonicalDualAxis ^ 2 = -1) ∧
    ((∀ x, IsUnitDualQuat (rigidMotionSample x)) ∧ (∃ x, (rigidMotionSample x).snd ≠ 0)) ∧
    (idqftRight 4 canonicalDualAxis (dqftRight 4 canonicalDualAxis rigidMotionSample) =
        rigidMotionSample ∧
      idqftLeft 4 canonicalDualAxis (dqftLeft 4 canonicalDualAxis rigidMotionSample) =
        rigidMotionSample) ∧
    ((∑ t, dualSqMag (dqftRight 4 canonicalDualAxis rigidMotionSample t)) =
      ∑ x, dualSqMag (rigidMotionSample x)) ∧
    (dqftLowPassRight 4 canonicalDualAxis 2 rigidMotionSample ≠ 0 ∧
      dqftHighPassRight 4 canonicalDualAxis 2 rigidMotionSample ≠ 0 ∧
      dqftLowPassRight 4 canonicalDualAxis 2 rigidMotionSample +
        dqftHighPassRight 4 canonicalDualAxis 2 rigidMotionSample = rigidMotionSample) ∧
    (dqftLowPassRight 4 canonicalDualAxis 2 rigidMotionSample =
      circConv 4 rigidMotionSample
        (filterImpulseRight 4 canonicalDualAxis (lowPassWeight 4 2))) := by
  refine ⟨⟨isPureDualQuat_canonicalDualAxis, isUnitDualQuat_canonicalDualAxis,
      fst_canonicalDualAxis_ne_zero, snd_canonicalDualAxis_ne_zero, canonicalDualAxis_sq⟩,
    ⟨isUnitDualQuat_rigidMotionSample, ?_⟩,
    ⟨idqftRight_dqftRight canonicalDualAxis_sq rigidMotionSample,
      idqftLeft_dqftLeft canonicalDualAxis_sq rigidMotionSample⟩,
    sum_dualSqMag_dqftRight isPureDualQuat_canonicalDualAxis isUnitDualQuat_canonicalDualAxis
      rigidMotionSample,
    ⟨?_, ?_, dqftLowPassRight_add_dqftHighPassRight canonicalDualAxis_sq 2 rigidMotionSample⟩,
    dqftFilterRight_eq_circConv canonicalDualAxis_sq (lowPassWeight 4 2) rigidMotionSample⟩
  · refine ⟨0, fun h0 ↦ ?_⟩
    have himI := congrArg (fun q : ℍ[ℝ] ↦ q.imI) h0
    simp [rigidMotionSample_def, Quaternion.ofVec_def, Quaternion.imI_mkVec] at himI
  · intro hlow
    have h0 := congrArg (fun g ↦ (dqftRight 4 canonicalDualAxis g 0).fst.re) hlow
    rw [dqftLowPassRight_def, dqftRight_dqftFilterRight canonicalDualAxis_sq, dqftRight_zero,
      Pi.zero_apply] at h0
    have hw0 : lowPassWeight 4 2 0 = 1 := by simp [lowPassWeight_def]
    rw [hw0, one_smul, dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four] at h0
    simp [rigidMotionSample_def, sqrt_four_eq_two] at h0
  · intro hhigh
    have h2 := congrArg (fun g ↦ (dqftRight 4 canonicalDualAxis g 2).fst.re) hhigh
    rw [dqftHighPassRight_def, dqftRight_dqftFilterRight canonicalDualAxis_sq, dqftRight_zero,
      Pi.zero_apply] at h2
    have hw2 : highPassWeight 4 2 2 = 1 := by simp [highPassWeight_def]
    rw [hw2, one_smul, dqftRight_eq_sum_dqftKernel, Fin.sum_univ_four, Nat.cast_ofNat,
      sqrt_four_eq_two] at h2
    simp [rigidMotionSample_def, dqftKernel_four_neg_two, dqftKernel_four_neg_four,
      dqftKernel_four_neg_six] at h2

end Papers.arxiv_2305_02802
