module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, "Gauss Circle Lattices with
   Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse
   Responses", arXiv:2606.04358, https://arxiv.org/abs/2606.04358. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04358.WeightedVolume
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


/-!
# Forward and Inverse GCP-ISM RIR Synthesis, Time-Frequency Assembly, and $T_{60}$ Calibration

Formalization of Sections 2.2–2.3 (`\label{SEC:FOR_INV_ISM_GCP}`, `\label{SEC:TIME_FREQ}`) of
Yuancheng Luo, *Gauss Circle Lattices with Geometric Convolutions for Synthesizing High Dimensional
Image-Source Room Impulse Responses* (`arXiv:2606.04358v2`), under standard Lean axioms.

## Main declarations

- `scaleRoom`, `ismBall_scaleRoom`, `ismCount_scaleRoom`, `ismArea_scaleRoom`,
  `ismWeightedArea_scaleRoom`, `scaledLutBinCount`, `scaledLutBinCount_natCast`:
  coordinate-scaling invariance $S^{\{\lambda\}}(\lambda k, N) = S(k, N)$ and
  $\ddot{S}^{\{\lambda\}}(\lambda^2 q, N) = \ddot{S}(q, N)$ (`EQ:GCP_ISM_SCALE_EQUIV`) and
  quadratically spaced lookup-table (LUT) bin counts (`FIG:MEMO_MAP`).
- `sampleDist`, `forwardRIR`, `forwardRIRLut`, `forwardRIRLut_eq_forwardRIR_of_int_sq`,
  `forwardRIR_nonneg`, `forwardRIRLut_nonneg`: uniform-step forward RIR finite-difference synthesis
  (`EQ:SAMPLING_FORWARD`), thresholded $\lambda$-scaled LUT forward RIR (`EQ:SAMPLING_FORWARD_LUT`),
  exact coincidence on integer squared sample distances, and nonnegativity for nonnegative real
  reflection coefficients.
- `normSinc`, `lanczosKernel`, `inverseRIRJumpSum`, `inverseRIRLut`,
  `inverseRIRLut_eq_shell_sum`, `quantizedDelay_error_le`: normalized sinc and Lanczos
  interpolation kernels, atomic Stieltjes jump integral evaluation (`EQ:SAMPLING_INV`),
  $\lambda$-scaled LUT inverse RIR (`EQ:SAMPLING_INV_LUT`), exact spherical-shell reduction, and
  $O(1 / (c T_s \lambda))$ delay-quantization error bound.
- `freqGrid`, `assembleTimeFreqRIR`, `assembleTimeFreqRIR_eq_sum_idft`,
  `assembleTimeFreqRIR_of_freqIndep`, `rt60ReflDb`, `rt60ReflMag`, `rt60ReflMag_pos`,
  `rt60ReflMag_lt_one`, `rt60_axial_attenuation`: frequency-grid RIR assembly via `ZMod.dft.symm`
  and delay-shifted summation (`EQ:ASSEMBLE_FREQ`), reduction for frequency-independent wall
  coefficients, and Sabine/Eyring-style $T_{60}$ axial reflection magnitude calibration (`EQ:RT60`).

## Source correspondence

- `luo_lattice_sub_camera_2.tex` (`arXiv:2606.04358v2`):
  - `EQ:GCP_ISM_SCALE_EQUIV`, `FIG:MEMO_MAP`: `scaleRoom`, `ismBall_scaleRoom`,
    `ismCount_scaleRoom`, `ismArea_scaleRoom`, `ismWeightedArea_scaleRoom`, `scaledLutBinCount`,
    `scaledLutBinCount_natCast`
  - `EQ:SAMPLING_FORWARD`, `EQ:SAMPLING_FORWARD_LUT`: `sampleDist`, `forwardRIR`, `forwardRIRLut`,
    `forwardRIRLut_eq_forwardRIR_of_int_sq`, `forwardRIR_nonneg`, `forwardRIRLut_nonneg`
  - `EQ:SAMPLING_INV`, `EQ:SAMPLING_INV_LUT`: `normSinc`, `lanczosKernel`, `inverseRIRJumpSum`,
    `inverseRIRLut`, `inverseRIRLut_eq_shell_sum`, `quantizedDelay_error_le`
  - `EQ:ASSEMBLE_FREQ`: `freqGrid`, `assembleTimeFreqRIR`, `assembleTimeFreqRIR_eq_sum_idft`,
    `assembleTimeFreqRIR_of_freqIndep`
  - `EQ:RT60`: `rt60ReflDb`, `rt60ReflMag`, `rt60ReflMag_pos`, `rt60ReflMag_lt_one`,
    `rt60_axial_attenuation`
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

open scoped BigOperators ZMod

/-! ### Coordinate Scaling Equivalence and Lookup-Table Resolution -/

section CoordinateScaling

/-- Uniformly scale an $N$-dimensional orthotope room `R` (side lengths, source position, and
receiver position) by a strictly positive factor `c > 0`. -/
def scaleRoom {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) : OrthotopeRoom N where
  dim := c • R.dim
  source := c • R.source
  receiver := c • R.receiver
  dim_pos n := mul_pos hc (R.dim_pos n)
  source_mem n := by
    change |c * R.source n| ≤ c * R.dim n / 2
    rw [abs_mul, abs_of_pos hc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (R.source_mem n) hc.le
  receiver_mem n := by
    change |c * R.receiver n| ≤ c * R.dim n / 2
    rw [abs_mul, abs_of_pos hc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (R.receiver_mem n) hc.le

@[simp] lemma scaleRoom_dim {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) :
    (scaleRoom R hc).dim = c • R.dim := rfl

@[simp] lemma scaleRoom_source {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) :
    (scaleRoom R hc).source = c • R.source := rfl

@[simp] lemma scaleRoom_receiver {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) :
    (scaleRoom R hc).receiver = c • R.receiver := rfl

/-- Scaling the orthotope room and radius by `c > 0` leaves the image-source ball invariant. -/
theorem ismBall_scaleRoom {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    ismBall (scaleRoom R hc) (c * k) = ismBall R k := by
  ext ν
  rw [mem_ismBall_iff, mem_ismBall_iff]
  change imageDist (c • R.dim) (c • R.source) (c • R.receiver) ν ≤ c * k ↔
    imageDist R.dim R.source R.receiver ν ≤ k
  rw [imageDist_mul hc.le]
  exact mul_le_mul_iff_of_pos_left hc

/-- Coordinate-scaling invariance of the unweighted image-source count (`EQ:GCP_ISM_SCALE_EQUIV`):
$S^{\{\lambda\}}(\lambda k, N) = S(k, N)$. -/
theorem ismCount_scaleRoom {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    ismCount (scaleRoom R hc) (c * k) = ismCount R k :=
  congrArg Finset.card (ismBall_scaleRoom R hc k)

/-- Coordinate-scaling invariance of the unweighted GCP-ISM area function:
$\hat{S}^{\{\lambda\}}(\lambda^2 q, N) = \hat{S}(q, N)$. -/
theorem ismArea_scaleRoom {N : ℕ} (R : OrthotopeRoom N) {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ismArea (scaleRoom R hc) (c ^ 2 * q) = ismArea R q := by
  by_cases hq : q < 0
  · have hcq : c ^ 2 * q < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hq
    rw [ismArea_of_neg _ hcq, ismArea_of_neg _ hq]
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    have hcq0 : 0 ≤ c ^ 2 * q := mul_nonneg (sq_nonneg c) hq0
    rw [ismArea_eq_ismCount_sqrt _ hcq0, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
      ismCount_scaleRoom R hc, ismArea_eq_ismCount_sqrt _ hq0]

/-- Coordinate-scaling invariance of the reflection-weighted GCP-ISM volume function
(`EQ:GCP_ISM_SCALE_EQUIV`): $\ddot{S}^{\{\lambda\}}(\lambda^2 q, N) = \ddot{S}(q, N)$. -/
theorem ismWeightedArea_scaleRoom {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ismWeightedArea (scaleRoom R hc) γPos γNeg (c ^ 2 * q) = ismWeightedArea R γPos γNeg q := by
  by_cases hq : q < 0
  · have hcq : c ^ 2 * q < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hq
    rw [ismWeightedArea_of_neg _ _ _ hcq, ismWeightedArea_of_neg _ _ _ hq]
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    have hcq0 : 0 ≤ c ^ 2 * q := mul_nonneg (sq_nonneg c) hq0
    rw [ismWeightedArea_eq_sum_ismBall _ _ _ hcq0, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
      ismBall_scaleRoom R hc, ismWeightedArea_eq_sum_ismBall _ _ _ hq0]

/-- Number of integer squared-distance LUT entries represented between distances $k_1$ and $k_2$
in a $\lambda$-scaled table (`FIG:MEMO_MAP`):
$\lfloor \lambda^2 k_2^2 \rfloor - \lceil \lambda^2 k_1^2 \rceil$. -/
noncomputable def scaledLutBinCount (lam : ℕ) (k1 k2 : ℝ) : ℤ :=
  Int.floor ((lam : ℝ) ^ 2 * k2 ^ 2) - Int.ceil ((lam : ℝ) ^ 2 * k1 ^ 2)

lemma scaledLutBinCount_def (lam : ℕ) (k1 k2 : ℝ) :
    scaledLutBinCount lam k1 k2 =
      Int.floor ((lam : ℝ) ^ 2 * k2 ^ 2) - Int.ceil ((lam : ℝ) ^ 2 * k1 ^ 2) := rfl

/-- Exact quadratic bin-count formula (`FIG:MEMO_MAP`) at natural-number distances $k_1, k_2$:
$\lambda^2 (k_2^2 - k_1^2)$. -/
theorem scaledLutBinCount_natCast (lam k1 k2 : ℕ) :
    scaledLutBinCount lam k1 k2 = (lam : ℤ) ^ 2 * ((k2 : ℤ) ^ 2 - (k1 : ℤ) ^ 2) := by
  have h1 : (lam : ℝ) ^ 2 * (k1 : ℝ) ^ 2 = (((lam : ℤ) ^ 2 * (k1 : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : (lam : ℝ) ^ 2 * (k2 : ℝ) ^ 2 = (((lam : ℤ) ^ 2 * (k2 : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [scaledLutBinCount_def, h1, h2, Int.floor_intCast, Int.ceil_intCast]
  ring

end CoordinateScaling

/-! ### Forward GCP-ISM RIR Constructions -/

section ForwardRIR

/-- Discrete acoustic propagation distance $k_i = c T_s i$ at sample index `i`. -/
def sampleDist (c Ts : ℝ) (i : ℕ) : ℝ := c * Ts * (i : ℝ)

lemma sampleDist_def (c Ts : ℝ) (i : ℕ) : sampleDist c Ts i = c * Ts * (i : ℝ) := rfl

@[simp] lemma sampleDist_zero (c Ts : ℝ) : sampleDist c Ts 0 = 0 := by
  simp [sampleDist]

lemma sampleDist_nonneg {c Ts : ℝ} (hc : 0 ≤ c) (hTs : 0 ≤ Ts) (i : ℕ) :
    0 ≤ sampleDist c Ts i := by
  rw [sampleDist_def]
  exact mul_nonneg (mul_nonneg hc hTs) (Nat.cast_nonneg i)

lemma sampleDist_mono {c Ts : ℝ} (hc : 0 ≤ c) (hTs : 0 ≤ Ts) {i j : ℕ} (hij : i ≤ j) :
    sampleDist c Ts i ≤ sampleDist c Ts j := by
  rw [sampleDist_def, sampleDist_def]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (mul_nonneg hc hTs)

/-- Direct forward GCP-ISM RIR sample $h(i)$ (`EQ:SAMPLING_FORWARD`), obtained by taking the
finite difference $\ddot{S}(k_{i+1}^2, N) - \ddot{S}(k_i^2, N)$ weighted by the spherical
attenuation $k_i^{-(N-1)/2}$ (guarded to `0` at $k_0 = 0$). -/
noncomputable def forwardRIR {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts : ℝ) (i : ℕ) : ℂ :=
  ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
    (ismWeightedArea R γPos γNeg (sampleDist c Ts (i + 1) ^ 2) -
      ismWeightedArea R γPos γNeg (sampleDist c Ts i ^ 2))

lemma forwardRIR_def {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts : ℝ) (i : ℕ) :
    forwardRIR R γPos γNeg c Ts i =
      ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
        (ismWeightedArea R γPos γNeg (sampleDist c Ts (i + 1) ^ 2) -
          ismWeightedArea R γPos γNeg (sampleDist c Ts i ^ 2)) := rfl

@[simp] theorem forwardRIR_zero {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts : ℝ) : forwardRIR R γPos γNeg c Ts 0 = 0 := by
  simp [forwardRIR_def]

/-- Thresholded $\lambda$-scaled LUT forward GCP-ISM RIR sample $\ddot{h}(i, N)$
(`EQ:SAMPLING_FORWARD_LUT`): uses direct evaluation of $\ddot{S}(k_i^2, N)$ for $k_i \le k_E$
and quantized LUT queries at $q_i = \lambda^2 \lceil k_i^2 \rceil$ for $k_i > k_E$. -/
noncomputable def forwardRIRLut {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kE : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ) : ℂ :=
  ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
    if kE < sampleDist c Ts i then
      ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg
        (((lam : ℝ) ^ 2) * (Int.ceil (sampleDist c Ts (i + 1) ^ 2) : ℝ)) -
      ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg
        (((lam : ℝ) ^ 2) * (Int.ceil (sampleDist c Ts i ^ 2) : ℝ))
    else
      ismWeightedArea R γPos γNeg (sampleDist c Ts (i + 1) ^ 2) -
      ismWeightedArea R γPos γNeg (sampleDist c Ts i ^ 2)

lemma forwardRIRLut_def {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kE : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ) :
    forwardRIRLut R γPos γNeg c Ts kE hlam i =
      ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
        if kE < sampleDist c Ts i then
          ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg
            (((lam : ℝ) ^ 2) * (Int.ceil (sampleDist c Ts (i + 1) ^ 2) : ℝ)) -
          ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg
            (((lam : ℝ) ^ 2) * (Int.ceil (sampleDist c Ts i ^ 2) : ℝ))
        else
          ismWeightedArea R γPos γNeg (sampleDist c Ts (i + 1) ^ 2) -
          ismWeightedArea R γPos γNeg (sampleDist c Ts i ^ 2) := rfl

/-- When $k_i^2$ and $k_{i+1}^2$ are exact integers, `forwardRIRLut` agrees identically with
`forwardRIR` for every threshold $k_E$ and scaling factor $\lambda > 0$. -/
theorem forwardRIRLut_eq_forwardRIR_of_int_sq {N : ℕ} (R : OrthotopeRoom N)
    (γPos γNeg : Fin N → ℂ) (c Ts kE : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ)
    {a b : ℤ} (ha : sampleDist c Ts i ^ 2 = (a : ℝ))
    (hb : sampleDist c Ts (i + 1) ^ 2 = (b : ℝ)) :
    forwardRIRLut R γPos γNeg c Ts kE hlam i = forwardRIR R γPos γNeg c Ts i := by
  rw [forwardRIRLut_def, forwardRIR_def]
  split_ifs with hk
  · rw [ha, hb, Int.ceil_intCast, Int.ceil_intCast,
      ismWeightedArea_scaleRoom R γPos γNeg (Nat.cast_pos.mpr hlam) (b : ℝ),
      ismWeightedArea_scaleRoom R γPos γNeg (Nat.cast_pos.mpr hlam) (a : ℝ)]
  · rfl

private lemma ofReal_mul_nonneg_re_im {a : ℝ} {z : ℂ} (ha : 0 ≤ a)
    (hz : 0 ≤ z.re ∧ z.im = 0) :
    0 ≤ ((a : ℂ) * z).re ∧ ((a : ℂ) * z).im = 0 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, hz.2, mul_zero, add_zero]
  exact ⟨mul_nonneg ha hz.1, trivial⟩

/-- For nonnegative real wall-reflection coefficients and `0 ≤ c`, `0 ≤ Ts`, every direct forward
RIR sample `forwardRIR` is a nonnegative real number. -/
theorem forwardRIR_nonneg {N : ℕ} (R : OrthotopeRoom N) {γPos γNeg : Fin N → ℝ}
    (hPos : ∀ n, 0 ≤ γPos n) (hNeg : ∀ n, 0 ≤ γNeg n) {c Ts : ℝ}
    (hc : 0 ≤ c) (hTs : 0 ≤ Ts) (i : ℕ) :
    0 ≤ (forwardRIR R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) c Ts i).re ∧
      (forwardRIR R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) c Ts i).im = 0 := by
  have hk0 : 0 ≤ sampleDist c Ts i := sampleDist_nonneg hc hTs i
  have hk01 : sampleDist c Ts i ≤ sampleDist c Ts (i + 1) :=
    sampleDist_mono hc hTs (Nat.le_succ i)
  have hsq : sampleDist c Ts i ^ 2 ≤ sampleDist c Ts (i + 1) ^ 2 :=
    pow_le_pow_left₀ hk0 hk01 2
  exact ofReal_mul_nonneg_re_im (distAtten_nonneg hk0)
    (ismWeightedArea_sub_nonneg R hPos hNeg (sq_nonneg _) hsq)

/-- For nonnegative real wall-reflection coefficients and `0 ≤ c`, `0 ≤ Ts`, every LUT-based
forward RIR sample `forwardRIRLut` is a nonnegative real number. -/
theorem forwardRIRLut_nonneg {N : ℕ} (R : OrthotopeRoom N) {γPos γNeg : Fin N → ℝ}
    (hPos : ∀ n, 0 ≤ γPos n) (hNeg : ∀ n, 0 ≤ γNeg n) {c Ts : ℝ}
    (hc : 0 ≤ c) (hTs : 0 ≤ Ts) (kE : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ) :
    0 ≤ (forwardRIRLut R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) c Ts kE hlam i).re ∧
      (forwardRIRLut R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) c Ts kE hlam i).im = 0 := by
  have hk0 : 0 ≤ sampleDist c Ts i := sampleDist_nonneg hc hTs i
  have hk01 : sampleDist c Ts i ≤ sampleDist c Ts (i + 1) :=
    sampleDist_mono hc hTs (Nat.le_succ i)
  have hsq : sampleDist c Ts i ^ 2 ≤ sampleDist c Ts (i + 1) ^ 2 :=
    pow_le_pow_left₀ hk0 hk01 2
  rw [forwardRIRLut_def]
  split_ifs
  · have hceil0 : (0 : ℝ) ≤ (Int.ceil (sampleDist c Ts i ^ 2) : ℝ) :=
      Int.cast_nonneg_iff.mpr (Int.ceil_nonneg (sq_nonneg _))
    have hceil12 : (Int.ceil (sampleDist c Ts i ^ 2) : ℝ) ≤
        (Int.ceil (sampleDist c Ts (i + 1) ^ 2) : ℝ) :=
      Int.cast_le.mpr (Int.ceil_mono hsq)
    exact ofReal_mul_nonneg_re_im (distAtten_nonneg hk0)
      (ismWeightedArea_sub_nonneg _ hPos hNeg
        (mul_nonneg (sq_nonneg _) hceil0)
        (mul_le_mul_of_nonneg_left hceil12 (sq_nonneg _)))
  · exact ofReal_mul_nonneg_re_im (distAtten_nonneg hk0)
      (ismWeightedArea_sub_nonneg R hPos hNeg (sq_nonneg _) hsq)

end ForwardRIR

/-! ### Normalized Sinc, Lanczos Kernel, and Inverse RIR Constructions -/

section InverseRIR

/-- Normalized cardinal sine function $\mathrm{sinc}_{\pi}(x) = \sin(\pi x)/(\pi x)$ (`1` at
$x = 0$). -/
noncomputable def normSinc (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

lemma normSinc_def (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := rfl

@[simp] theorem normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc]

@[simp] theorem normSinc_neg (x : ℝ) : normSinc (-x) = normSinc x := by
  simp [normSinc, mul_neg]

/-- The normalized sinc function is bounded in absolute value by `1`. -/
theorem abs_normSinc_le_one (x : ℝ) : |normSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Vanishing of `normSinc` at every nonzero integer. -/
theorem normSinc_int_of_ne_zero {n : ℤ} (hn : n ≠ 0) : normSinc n = 0 := by
  have hne : Real.pi * (n : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [normSinc_def, Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div]

/-- Lanczos interpolation kernel $L(x, \alpha)$ (`EQ:SAMPLING_INV_LUT`): equals
$\mathrm{sinc}_{\pi}(x)\,\mathrm{sinc}_{\pi}(x/\alpha)$ for $\lvert x \rvert \le \alpha$
($\alpha > 0$), the Kronecker delta at $\alpha = 0$, and `0` otherwise. -/
noncomputable def lanczosKernel (x α : ℝ) : ℝ :=
  if α < 0 then 0
  else if α = 0 then (if x = 0 then 1 else 0)
  else if |x| ≤ α then normSinc x * normSinc (x / α)
  else 0

lemma lanczosKernel_def (x α : ℝ) :
    lanczosKernel x α =
      if α < 0 then 0
      else if α = 0 then (if x = 0 then 1 else 0)
      else if |x| ≤ α then normSinc x * normSinc (x / α)
      else 0 := rfl

/-- At the origin $x = 0$, the Lanczos kernel equals `1` for every window size $\alpha \ge 0$. -/
@[simp] theorem lanczosKernel_zero {α : ℝ} (hα : 0 ≤ α) : lanczosKernel 0 α = 1 := by
  rw [lanczosKernel_def]
  by_cases h0 : α = 0
  · simp [h0]
  · have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    simp [hpos.not_gt, h0, hα]

/-- Outside the window $\lvert x \rvert > \alpha$, the Lanczos kernel vanishes. -/
theorem lanczosKernel_eq_zero_of_abs_gt {x α : ℝ} (hx : α < |x|) : lanczosKernel x α = 0 := by
  rw [lanczosKernel_def]
  by_cases hneg : α < 0
  · simp [hneg]
  · by_cases h0 : α = 0
    · have hx0 : x ≠ 0 := abs_pos.mp (h0 ▸ hx)
      simp [h0, hx0]
    · simp [hneg, h0, not_le.mpr hx]

/-- At the window boundary $\lvert x \rvert = \alpha$ ($\alpha > 0$), the Lanczos kernel
vanishes continuously. -/
theorem lanczosKernel_boundary {x α : ℝ} (hα : 0 < α) (hx : |x| = α) :
    lanczosKernel x α = 0 := by
  rw [lanczosKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
  have hdiv : |x / α| = 1 := by
    rw [abs_div, abs_of_pos hα, hx, div_self hα.ne']
  rcases abs_eq (zero_le_one' ℝ) |>.mp hdiv with h1 | hm1
  · have h1' : x / α = (1 : ℤ) := by norm_num [h1]
    rw [h1', normSinc_int_of_ne_zero (by decide), mul_zero]
  · have hm1' : x / α = (-1 : ℤ) := by norm_num [hm1]
    rw [hm1', normSinc_int_of_ne_zero (by decide), mul_zero]

/-- The Lanczos kernel is uniformly bounded in absolute value by `1`. -/
theorem abs_lanczosKernel_le_one (x α : ℝ) : |lanczosKernel x α| ≤ 1 := by
  rw [lanczosKernel_def]
  split_ifs
  · simp
  · simp
  · simp
  · rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul (abs_normSinc_le_one x) (abs_normSinc_le_one (x / α)) (abs_nonneg _) zero_le_one
  · simp

/-- Exact Stieltjes atomic-jump evaluation of the continuous inverse GCP-ISM RIR integral
(`EQ:SAMPLING_INV`) up to horizon distance $\bar{k}$, summing sinc-interpolated fractional delays
over all image sources in `ismBall R (Real.sqrt (Int.ceil (kBar ^ 2) : ℝ))`. -/
noncomputable def inverseRIRJumpSum {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kBar : ℝ) (i : ℕ) : ℂ :=
  ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
    ∑ ν ∈ ismBall R (Real.sqrt (Int.ceil (kBar ^ 2) : ℝ)),
      reflWeight γPos γNeg ν *
        ((normSinc ((i : ℝ) - imageDist R.dim R.source R.receiver ν / (c * Ts)) : ℝ) : ℂ)

lemma inverseRIRJumpSum_def {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kBar : ℝ) (i : ℕ) :
    inverseRIRJumpSum R γPos γNeg c Ts kBar i =
      ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
        ∑ ν ∈ ismBall R (Real.sqrt (Int.ceil (kBar ^ 2) : ℝ)),
          reflWeight γPos γNeg ν *
            ((normSinc ((i : ℝ) - imageDist R.dim R.source R.receiver ν / (c * Ts)) : ℝ) : ℂ) :=
  rfl

/-- Discrete $\lambda$-scaled LUT inverse GCP-ISM RIR sample $\ddot{h}(i, N)$
(`EQ:SAMPLING_INV_LUT`) using forward differences of $\ddot{S}^{\{\lambda\}}(q, N)$ weighted
by the Lanczos kernel $L(i - \sqrt{q}/(c T_s \lambda), \alpha)$. -/
noncomputable def inverseRIRLut {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kBar α : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ) : ℂ :=
  ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
    ∑ q ∈ Finset.Icc (0 : ℤ) ((lam : ℤ) ^ 2 * Int.ceil (kBar ^ 2)),
      (ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg ((q + 1 : ℤ) : ℝ) -
        ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg (q : ℝ)) *
        ((lanczosKernel ((i : ℝ) - Real.sqrt (q : ℝ) / (c * Ts * (lam : ℝ))) α : ℝ) : ℂ)

lemma inverseRIRLut_def {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts kBar α : ℝ) {lam : ℕ} (hlam : 0 < lam) (i : ℕ) :
    inverseRIRLut R γPos γNeg c Ts kBar α hlam i =
      ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
        ∑ q ∈ Finset.Icc (0 : ℤ) ((lam : ℤ) ^ 2 * Int.ceil (kBar ^ 2)),
          (ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg ((q + 1 : ℤ) : ℝ) -
            ismWeightedArea (scaleRoom R (Nat.cast_pos.mpr hlam)) γPos γNeg (q : ℝ)) *
            ((lanczosKernel
              ((i : ℝ) - Real.sqrt (q : ℝ) / (c * Ts * (lam : ℝ))) α : ℝ) : ℂ) :=
  rfl

private lemma mem_shell_iff_qBin {N : ℕ} (R : OrthotopeRoom N) {lam : ℕ} (hlam : 0 < lam)
    {q : ℤ} (hq0 : 0 ≤ q) (ν : Fin N → ℤ) :
    ν ∈ ismBall (scaleRoom R (Nat.cast_pos.mpr hlam)) (Real.sqrt ((q + 1 : ℤ) : ℝ)) \
        ismBall (scaleRoom R (Nat.cast_pos.mpr hlam)) (Real.sqrt (q : ℝ)) ↔
      (q < ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2 ∧
        ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2 ≤ ((q + 1 : ℤ) : ℝ)) := by
  have hlamR : 0 < (lam : ℝ) := Nat.cast_pos.mpr hlam
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1R : 0 ≤ ((q + 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ q + 1 by omega)
  have hd : 0 ≤ (lam : ℝ) * imageDist R.dim R.source R.receiver ν :=
    mul_nonneg hlamR.le (imageDist_nonneg _ _ _ _)
  rw [Finset.mem_sdiff, mem_ismBall_iff, mem_ismBall_iff, not_le]
  change imageDist ((lam : ℝ) • R.dim) ((lam : ℝ) • R.source) ((lam : ℝ) • R.receiver) ν ≤
      Real.sqrt ((q + 1 : ℤ) : ℝ) ∧
    Real.sqrt (q : ℝ) <
      imageDist ((lam : ℝ) • R.dim) ((lam : ℝ) • R.source) ((lam : ℝ) • R.receiver) ν ↔ _
  rw [imageDist_mul hlamR.le, and_comm]
  constructor
  · rintro ⟨hgt, hle⟩
    refine ⟨?_, ?_⟩
    · calc (q : ℝ) = Real.sqrt (q : ℝ) ^ 2 := (Real.sq_sqrt hqR).symm
        _ < ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2 :=
            sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hd])
    · calc ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2
          ≤ Real.sqrt ((q + 1 : ℤ) : ℝ) ^ 2 := pow_le_pow_left₀ hd hle 2
        _ = ((q + 1 : ℤ) : ℝ) := Real.sq_sqrt hq1R
  · rintro ⟨hgt, hle⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq hd]
      exact Real.sqrt_lt_sqrt hqR hgt
    · rw [← Real.sqrt_sq hd]
      exact Real.sqrt_le_sqrt hle

private lemma qBin_eq_of_mem_shell {N : ℕ} (R : OrthotopeRoom N) {lam : ℕ} (hlam : 0 < lam)
    {q : ℤ} (hq0 : 0 ≤ q) {ν : Fin N → ℤ}
    (hν : ν ∈ ismBall (scaleRoom R (Nat.cast_pos.mpr hlam)) (Real.sqrt ((q + 1 : ℤ) : ℝ)) \
      ismBall (scaleRoom R (Nat.cast_pos.mpr hlam)) (Real.sqrt (q : ℝ))) :
    max 0 (Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2) - 1) = q := by
  obtain ⟨hgt, hle⟩ := (mem_shell_iff_qBin R hlam hq0 ν).mp hν
  have hceil : Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2) = q + 1 := by
    rw [Int.ceil_eq_iff]; push_cast at hle ⊢; exact ⟨by linarith, hle⟩
  rw [hceil]
  omega

/-- Exact spherical-shell reduction of `inverseRIRLut`: when source and receiver are distinct
(`R.source ≠ R.receiver`), `inverseRIRLut` reduces to a single lattice sum over
`ismBall R (Real.sqrt (((lam : ℤ) ^ 2 * Int.ceil (kBar ^ 2) + 1 : ℤ) : ℝ) / (lam : ℝ))` with
quantized squared-distance bins `qBin = max 0 (Int.ceil ((lam * d(ν)) ^ 2) - 1)`. -/
theorem inverseRIRLut_eq_shell_sum {N : ℕ} (R : OrthotopeRoom N) (hne : R.source ≠ R.receiver)
    (γPos γNeg : Fin N → ℂ) (c Ts kBar α : ℝ)
    {lam : ℕ} (hlam : 0 < lam) (i : ℕ) :
    inverseRIRLut R γPos γNeg c Ts kBar α hlam i =
      ((distAtten N (sampleDist c Ts i) : ℝ) : ℂ) *
        ∑ ν ∈ ismBall R
            (Real.sqrt (((lam : ℤ) ^ 2 * Int.ceil (kBar ^ 2) + 1 : ℤ) : ℝ) / (lam : ℝ)),
          let qBin : ℤ :=
            max 0 (Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2) - 1)
          reflWeight γPos γNeg ν *
            ((lanczosKernel
              ((i : ℝ) - Real.sqrt (qBin : ℝ) / (c * Ts * (lam : ℝ))) α : ℝ) : ℂ) := by
  rw [inverseRIRLut_def]
  congr 1
  set Q : ℤ := (lam : ℤ) ^ 2 * Int.ceil (kBar ^ 2)
  set Rlam : OrthotopeRoom N := scaleRoom R (Nat.cast_pos.mpr hlam)
  have hQ0 : 0 ≤ Q := mul_nonneg (sq_nonneg _) (Int.ceil_nonneg (sq_nonneg kBar))
  let shell : ℤ → Finset (Fin N → ℤ) := fun q ↦
    ismBall Rlam (Real.sqrt ((q + 1 : ℤ) : ℝ)) \ ismBall Rlam (Real.sqrt (q : ℝ))
  have hstep :
      ∑ q ∈ Finset.Icc (0 : ℤ) Q,
        (ismWeightedArea Rlam γPos γNeg ((q + 1 : ℤ) : ℝ) -
          ismWeightedArea Rlam γPos γNeg (q : ℝ)) *
          ((lanczosKernel ((i : ℝ) - Real.sqrt (q : ℝ) / (c * Ts * (lam : ℝ))) α : ℝ) : ℂ) =
      ∑ q ∈ Finset.Icc (0 : ℤ) Q, ∑ ν ∈ shell q,
        let qBin : ℤ :=
          max 0 (Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2) - 1)
        reflWeight γPos γNeg ν *
          ((lanczosKernel ((i : ℝ) - Real.sqrt (qBin : ℝ) / (c * Ts * (lam : ℝ))) α : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq0 : 0 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq0
    have hq1R : (q : ℝ) ≤ ((q + 1 : ℤ) : ℝ) := by exact_mod_cast (show q ≤ q + 1 by omega)
    rw [ismWeightedArea_sub_eq_sum_shell Rlam γPos γNeg hqR hq1R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    dsimp only
    rw [qBin_eq_of_mem_shell R hlam hq0 hν]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (0 : ℤ) Q) : Set ℤ) shell := by
    intro q₁ hq₁ q₂ hq₂ hne_q
    rw [Function.onFun, Finset.disjoint_left]
    intro ν hν₁ hν₂
    have h1 := (mem_shell_iff_qBin R hlam (Finset.mem_Icc.mp hq₁).1 ν).mp hν₁
    have h2 := (mem_shell_iff_qBin R hlam (Finset.mem_Icc.mp hq₂).1 ν).mp hν₂
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have hle : ((q₁ + 1 : ℤ) : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (show q₁ + 1 ≤ q₂ by omega)
      linarith
    · exact hne_q rfl
    · have hle : ((q₂ + 1 : ℤ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (show q₂ + 1 ≤ q₁ by omega)
      linarith
  have hbiUnion :
      (Finset.Icc (0 : ℤ) Q).biUnion shell =
        ismBall R (Real.sqrt ((Q + 1 : ℤ) : ℝ) / (lam : ℝ)) := by
    have hlamR : 0 < (lam : ℝ) := Nat.cast_pos.mpr hlam
    ext ν
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hν⟩
      obtain ⟨_, hle⟩ := (mem_shell_iff_qBin R hlam (Finset.mem_Icc.mp hq).1 ν).mp hν
      have hqQ_int : q + 1 ≤ Q + 1 := by
        have hleQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        omega
      have hqQ : ((q + 1 : ℤ) : ℝ) ≤ ((Q + 1 : ℤ) : ℝ) := by exact_mod_cast hqQ_int
      rw [mem_ismBall_iff]
      have hd_le : (lam : ℝ) * imageDist R.dim R.source R.receiver ν ≤
          Real.sqrt ((Q + 1 : ℤ) : ℝ) := by
        rw [← Real.sqrt_sq (mul_nonneg hlamR.le (imageDist_nonneg _ _ _ _))]
        exact Real.sqrt_le_sqrt (hle.trans hqQ)
      exact (le_div_iff₀' hlamR).mpr hd_le
    · intro hν
      have hpos : 0 < imageDist R.dim R.source R.receiver ν := imageDist_pos_of_ne R hne ν
      have hd_pos : 0 < (lam : ℝ) * imageDist R.dim R.source R.receiver ν := mul_pos hlamR hpos
      have hd_le : (lam : ℝ) * imageDist R.dim R.source R.receiver ν ≤
          Real.sqrt ((Q + 1 : ℤ) : ℝ) :=
        (le_div_iff₀' hlamR).mp (mem_ismBall_iff.mp hν)
      have hd_sq_le : ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2 ≤
          ((Q + 1 : ℤ) : ℝ) := by
        calc ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2
            ≤ Real.sqrt ((Q + 1 : ℤ) : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le 2
          _ = ((Q + 1 : ℤ) : ℝ) :=
              Real.sq_sqrt (by exact_mod_cast (show (0 : ℤ) ≤ Q + 1 by omega))
      set cVal : ℤ := Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2)
      have hc1 : 1 ≤ cVal := by
        have hsq_pos : 0 < ((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2 :=
          sq_pos_of_pos hd_pos
        have hc_pos : (0 : ℤ) < cVal := Int.ceil_pos.mpr hsq_pos
        omega
      have hcQ : cVal ≤ Q + 1 := Int.ceil_le.mpr hd_sq_le
      refine ⟨cVal - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (mem_shell_iff_qBin R hlam (by omega) ν).mpr ?_⟩
      have hceil_bounds := Int.ceil_eq_iff.mp (rfl : cVal = cVal)
      push_cast at hceil_bounds ⊢
      exact ⟨by linarith [hceil_bounds.1], by linarith [hceil_bounds.2]⟩
  rw [hstep, ← Finset.sum_biUnion hdisj, hbiUnion]

/-- Delay quantization error bound for `inverseRIRLut`: the quantized fractional sample delay
$\sqrt{q_{\mathrm{bin}}} / (c T_s \lambda)$ approximates $d(\boldsymbol{\nu}) / (c T_s)$ within
at most $1 / (c T_s \lambda)$ samples for all $c, T_s > 0$ and $\lambda \ge 1$. -/
theorem quantizedDelay_error_le {N : ℕ} (R : OrthotopeRoom N) {c Ts : ℝ}
    (hc : 0 < c) (hTs : 0 < Ts) {lam : ℕ} (hlam : 0 < lam) (ν : Fin N → ℤ) :
    let qBin : ℤ :=
      max 0 (Int.ceil (((lam : ℝ) * imageDist R.dim R.source R.receiver ν) ^ 2) - 1)
    |Real.sqrt (qBin : ℝ) / (c * Ts * (lam : ℝ)) -
        imageDist R.dim R.source R.receiver ν / (c * Ts)| ≤
      1 / (c * Ts * (lam : ℝ)) := by
  dsimp only
  have hlamR : 0 < (lam : ℝ) := Nat.cast_pos.mpr hlam
  have hdenom : 0 < c * Ts * (lam : ℝ) := mul_pos (mul_pos hc hTs) hlamR
  set y : ℝ := (lam : ℝ) * imageDist R.dim R.source R.receiver ν
  set qBin : ℤ := max 0 (Int.ceil (y ^ 2) - 1)
  have hy0 : 0 ≤ y := mul_nonneg hlamR.le (imageDist_nonneg _ _ _ _)
  have hq0 : 0 ≤ (qBin : ℝ) := Int.cast_nonneg_iff.mpr (le_max_left 0 _)
  have hsqrt_le : Real.sqrt (qBin : ℝ) ≤ y + 1 := by
    rcases le_or_gt (Int.ceil (y ^ 2) - 1) 0 with hle | hgt
    · have hq : qBin = 0 := max_eq_left hle
      rw [hq, Int.cast_zero, Real.sqrt_zero]
      linarith
    · have hq : qBin = Int.ceil (y ^ 2) - 1 := max_eq_right hgt.le
      have hlt : (qBin : ℝ) < y ^ 2 := by
        have h := (Int.ceil_eq_iff (a := y ^ 2) (z := Int.ceil (y ^ 2)) |>.mp rfl).1
        rw [hq]; push_cast; linarith
      have hsq : (qBin : ℝ) ≤ (y + 1) ^ 2 := by nlinarith
      calc Real.sqrt (qBin : ℝ) ≤ Real.sqrt ((y + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = y + 1 := Real.sqrt_sq (by linarith)
  have hle_sqrt : y ≤ Real.sqrt (qBin : ℝ) + 1 := by
    have hy_sq : y ^ 2 ≤ (qBin : ℝ) + 1 := by
      have hceil : y ^ 2 ≤ (Int.ceil (y ^ 2) : ℝ) := Int.le_ceil (y ^ 2)
      have hmax : Int.ceil (y ^ 2) ≤ qBin + 1 := by
        have : Int.ceil (y ^ 2) - 1 ≤ qBin := le_max_right _ _
        omega
      have hmaxR : (Int.ceil (y ^ 2) : ℝ) ≤ (qBin : ℝ) + 1 := by exact_mod_cast hmax
      linarith
    have hsq : y ^ 2 ≤ (Real.sqrt (qBin : ℝ) + 1) ^ 2 := by
      have h2 : 0 ≤ 2 * Real.sqrt (qBin : ℝ) := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
      have hsq_q : Real.sqrt (qBin : ℝ) ^ 2 = (qBin : ℝ) := Real.sq_sqrt hq0
      nlinarith
    calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (qBin : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (qBin : ℝ) + 1 := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (qBin : ℝ)])
  have habs : |Real.sqrt (qBin : ℝ) - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrew : Real.sqrt (qBin : ℝ) / (c * Ts * (lam : ℝ)) -
      imageDist R.dim R.source R.receiver ν / (c * Ts) =
      (Real.sqrt (qBin : ℝ) - y) / (c * Ts * (lam : ℝ)) := by
    dsimp only [y]
    field_simp [hc.ne', hTs.ne', hlamR.ne']
  rw [hrew, abs_div, abs_of_pos hdenom]
  exact div_le_div_of_nonneg_right habs hdenom.le

end InverseRIR

/-! ### Time-Frequency RIR Assembly and $T_{60}$ Reflection Calibration -/

section TimeFreqAndRT60

/-- Uniformly spaced angular frequency grid point $\omega_m = 2\pi m / P$ (`EQ:ASSEMBLE_FREQ`). -/
noncomputable def freqGrid (P m : ℕ) : ℝ := 2 * Real.pi * (m : ℝ) / (P : ℝ)

lemma freqGrid_def (P m : ℕ) : freqGrid P m = 2 * Real.pi * (m : ℝ) / (P : ℝ) := rfl

@[simp] lemma freqGrid_zero (P : ℕ) : freqGrid P 0 = 0 := by
  simp [freqGrid]

lemma freqGrid_nonneg (P m : ℕ) : 0 ≤ freqGrid P m := by
  rw [freqGrid_def]
  positivity

/-- Time-frequency RIR assembly (`EQ:ASSEMBLE_FREQ`):
$h(i) = \frac{1}{P} \sum_{n=0}^{P-1} \sum_{m=0}^{P-1} H(i - n, \omega_m) e^{j (2\pi / P) m n}$. -/
noncomputable def assembleTimeFreqRIR (H : ℤ → ℝ → ℂ) (P : ℕ) (i : ℤ) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ n ∈ Finset.range P, ∑ m ∈ Finset.range P,
    H (i - (n : ℤ)) (freqGrid P m) *
      Complex.exp (Complex.I * ((2 * Real.pi / (P : ℝ) * (m : ℝ) * (n : ℝ) : ℝ) : ℂ))

lemma assembleTimeFreqRIR_def (H : ℤ → ℝ → ℂ) (P : ℕ) (i : ℤ) :
    assembleTimeFreqRIR H P i =
      ((P : ℂ)⁻¹) * ∑ n ∈ Finset.range P, ∑ m ∈ Finset.range P,
        H (i - (n : ℤ)) (freqGrid P m) *
          Complex.exp (Complex.I * ((2 * Real.pi / (P : ℝ) * (m : ℝ) * (n : ℝ) : ℝ) : ℂ)) :=
  rfl

private lemma sum_range_eq_sum_zmod (P : ℕ) [NeZero P] (f : ℕ → ℂ) :
    ∑ n ∈ Finset.range P, f n = ∑ n : ZMod P, f n.val := by
  refine Finset.sum_bij (fun n _ ↦ (n : ZMod P))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun n₁ hn₁ n₂ hn₂ h ↦ by
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hn₂)] at h1)
    (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
    (fun n hn ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)])

/-- Equivalence of `assembleTimeFreqRIR` with the delay-shifted sum of inverse discrete Fourier
transforms `ZMod.dft.symm` over `ZMod P` (`EQ:ASSEMBLE_FREQ`). -/
theorem assembleTimeFreqRIR_eq_sum_idft (H : ℤ → ℝ → ℂ) (P : ℕ) [NeZero P] (i : ℤ) :
    assembleTimeFreqRIR H P i =
      ∑ n : ZMod P, (ZMod.dft.symm fun m : ZMod P ↦ H (i - (n.val : ℤ)) (freqGrid P m.val)) n := by
  rw [assembleTimeFreqRIR_def, Finset.mul_sum, sum_range_eq_sum_zmod]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ZMod.invDFT_apply, smul_eq_mul, sum_range_eq_sum_zmod]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  have hcast : m * n = (((m.val * n.val : ℕ) : ℤ) : ZMod P) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val m, ← ZMod.natCast_zmod_val n]
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- When the frequency-dependent transfer response $H(j, \omega) = H_0(j)$ is independent of
$\omega$ and $P > 0$, `assembleTimeFreqRIR` collapses identically to $H_0(i)$. -/
theorem assembleTimeFreqRIR_of_freqIndep (H : ℤ → ℝ → ℂ) (H₀ : ℤ → ℂ)
    (hIndep : ∀ (j : ℤ) (ω : ℝ), H j ω = H₀ j) {P : ℕ} (hP : 0 < P) (i : ℤ) :
    assembleTimeFreqRIR H P i = H₀ i := by
  have : NeZero P := ⟨Nat.ne_of_gt hP⟩
  rw [assembleTimeFreqRIR_eq_sum_idft]
  have hconst : ∀ n : ZMod P,
      (ZMod.dft.symm fun m : ZMod P ↦ H (i - (n.val : ℤ)) (freqGrid P m.val)) n =
        if n = 0 then H₀ (i - (n.val : ℤ)) else 0 := by
    intro n
    have hfun : (fun m : ZMod P ↦ H (i - (n.val : ℤ)) (freqGrid P m.val)) =
        ZMod.dft (fun k : ZMod P ↦ if k = 0 then H₀ (i - (n.val : ℤ)) else 0) := by
      ext m
      rw [hIndep, ZMod.dft_apply]
      simp
    rw [hfun, ZMod.dft.symm_apply_apply]
  have hsum :
      ∑ n : ZMod P, (ZMod.dft.symm fun m : ZMod P ↦ H (i - (n.val : ℤ)) (freqGrid P m.val)) n =
        ∑ n : ZMod P, (if n = 0 then H₀ (i - (n.val : ℤ)) else 0) :=
    Finset.sum_congr rfl fun n _ ↦ hconst n
  rw [hsum]
  simp

/-- Decibel wall-reflection attenuation per axial pass (`EQ:RT60`):
$\lvert \Gamma(\omega) \rvert_{\mathrm{dB}} = -60 \ell / (c T_{60} \sqrt{\xi})$. -/
noncomputable def rt60ReflDb (ℓ c T60 xi : ℝ) : ℝ :=
  -60 * ℓ / (c * T60 * Real.sqrt xi)

lemma rt60ReflDb_def (ℓ c T60 xi : ℝ) :
    rt60ReflDb ℓ c T60 xi = -60 * ℓ / (c * T60 * Real.sqrt xi) := rfl

/-- Linear wall-reflection magnitude $\lvert \Gamma(\omega) \rvert =
10^{\lvert \Gamma(\omega) \rvert_{\mathrm{dB}} / 20}$ calibrated for reverberation time $T_{60}$
(`EQ:RT60`). -/
noncomputable def rt60ReflMag (ℓ c T60 xi : ℝ) : ℝ :=
  (10 : ℝ) ^ (rt60ReflDb ℓ c T60 xi / 20)

lemma rt60ReflMag_def (ℓ c T60 xi : ℝ) :
    rt60ReflMag ℓ c T60 xi = (10 : ℝ) ^ (rt60ReflDb ℓ c T60 xi / 20) := rfl

/-- The calibrated wall-reflection magnitude `rt60ReflMag` is strictly positive for all real
parameters. -/
theorem rt60ReflMag_pos (ℓ c T60 xi : ℝ) : 0 < rt60ReflMag ℓ c T60 xi :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- For strictly positive room dimension $\ell$, sound speed $c$, target reverberation time
$T_{60}$, and stochastic phase-inversion power $\xi$, the calibrated reflection magnitude is
strictly dissipative ($\lvert \Gamma \rvert < 1$). -/
theorem rt60ReflMag_lt_one {ℓ c T60 xi : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hT : 0 < T60) (hxi : 0 < xi) : rt60ReflMag ℓ c T60 xi < 1 := by
  rw [rt60ReflMag_def]
  refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
  rw [rt60ReflDb_def]
  have hden : 0 < c * T60 * Real.sqrt xi := mul_pos (mul_pos hc hT) (Real.sqrt_pos.mpr hxi)
  have hneg : -60 * ℓ / (c * T60 * Real.sqrt xi) < 0 := div_neg_of_neg_of_pos (by linarith) hden
  linarith

/-- Exact $60\,\mathrm{dB}$ axial decay identity (`EQ:RT60`): multiplying the per-pass decibel
reflection loss by the expected number of axial passes $c T_{60} \sqrt{\xi} / \ell$ in $T_{60}$
seconds yields $-60\,\mathrm{dB}$. -/
theorem rt60_axial_attenuation {ℓ c T60 xi : ℝ} (hℓ : ℓ ≠ 0) (hc : c ≠ 0)
    (hT : T60 ≠ 0) (hxi : 0 < xi) :
    (c * T60 * Real.sqrt xi / ℓ) * rt60ReflDb ℓ c T60 xi = -60 := by
  have hsqrt : Real.sqrt xi ≠ 0 := (Real.sqrt_pos.mpr hxi).ne'
  rw [rt60ReflDb_def]
  field_simp [hℓ, hc, hT, hsqrt]

end TimeFreqAndRT60

end Papers.arxiv_2606_04358
