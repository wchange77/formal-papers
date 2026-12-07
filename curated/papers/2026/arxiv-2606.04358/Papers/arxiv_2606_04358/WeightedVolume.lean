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

public import Papers.arxiv_2606_04358.ImageSourceCount
public import Papers.arxiv_2606_04358.GaussCircle
public import Papers.arxiv_2606_04358.BoundsAndExtrema


/-!
# Reflection-Weighted GCP-ISM Volume Function, Analytic Base Case, and Geometric Convolution

Formalization of the reflection-weighted GCP-ISM volume function (`EQ:IS_GCP_MEMO_WT`), its
equivalence with the reflection-weighted lattice sum over `ismBall`, the 1D analytic
geometric-series closed form (`EQ:IS_GCP_MEMO_WT_REFL_BASE`), and the integer-parameter sparse
reflection-kernel convolution and zero-padded DFT formulas (`EQ:IS_GCP_MEMO_WT_REFL_CONV`,
`EQ:IS_GCP_COUNT_MEMO_CONV_FFT`) from Section 2.1 (`\label{SEC:ISM_GCP}`) of Yuancheng Luo,
*Gauss Circle Lattices with Geometric Convolutions for Synthesizing High Dimensional Image-Source
Room Impulse Responses* (`arXiv:2606.04358v2`).

## Main declarations

- `ismWeightedArea`, `ismWeightedArea_of_neg`, `ismWeightedArea_zero_dim`, `ismWeightedArea_one`,
  `ismWeightedArea_succ`: area-indexed reflection-weighted volume function $\ddot{S}(q, N)$
  (`EQ:IS_GCP_MEMO_WT`) and its base cases and coordinate-slice recurrence.
- `ismWeightedArea_eq_sum_ismBall`, `ismWeightedArea_ones`, `ismWeightedArea_nonneg`,
  `ismWeightedArea_sub_eq_sum_shell`, `ismWeightedArea_sub_nonneg`: exact equivalence with the
  reflection-weighted sum over `ismBall R (Real.sqrt q)`, specialization to `ismArea`,
  nonnegativity for nonnegative real reflection coefficients, and spherical-shell finite
  differences.
- `ismWeightedArea_one_closed`, `ismWeightedArea_fig4Room_axis0_four`: analytic 1D geometric-series
  closed form (`EQ:IS_GCP_MEMO_WT_REFL_BASE`) and concrete evaluation on the first axis of
  `fig4Room`.
- `IntOrthotopeRoom`, `intSignedOffset1D`, `posReflKernel`, `negReflKernel`,
  `ismWeightedArea_succ_eq_conv`, `ismWeightedArea_succ_eq_sum_self`,
  `ismWeightedArea_eq_addRingConvolution`, `ismWeightedArea_cyclicConv_dft`: integer-parameter
  room carrier, sparse positive/negative reflection kernels $\bar{f}(\tau, N)$ and
  $\underline{f}(\tau, N)$, `DiscreteConvolution.addRingConvolution` identity
  (`EQ:IS_GCP_MEMO_WT_REFL_CONV`), and zero-padded `ZMod.dft.symm` convolution theorem for
  $L \ge 2 k^2 + 1$ (`EQ:IS_GCP_COUNT_MEMO_CONV_FFT`).

## Source correspondence

- `luo_lattice_sub_camera_2.tex` (`arXiv:2606.04358v2`):
  - `EQ:IS_GCP_MEMO_WT`: `ismWeightedArea`, `ismWeightedArea_of_neg`, `ismWeightedArea_zero_dim`,
    `ismWeightedArea_one`, `ismWeightedArea_succ`, `ismWeightedArea_eq_sum_ismBall`,
    `ismWeightedArea_ones`, `ismWeightedArea_nonneg`, `ismWeightedArea_sub_eq_sum_shell`
  - `EQ:IS_GCP_MEMO_WT_REFL_BASE`: `ismWeightedArea_one_closed`,
    `ismWeightedArea_fig4Room_axis0_four`
  - `EQ:IS_GCP_MEMO_WT_REFL_CONV`: `IntOrthotopeRoom`, `intSignedOffset1D`, `posReflKernel`,
    `negReflKernel`, `ismWeightedArea_succ_eq_conv`, `ismWeightedArea_succ_eq_sum_self`,
    `ismWeightedArea_eq_addRingConvolution`
  - `EQ:IS_GCP_COUNT_MEMO_CONV_FFT`: `ismWeightedArea_cyclicConv_dft`
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

open scoped BigOperators DiscreteConvolution ZMod

/-! ### Reflection-Weighted GCP-ISM Volume Function -/

section WeightedVolume

/-- Area-indexed reflection-weighted GCP-ISM volume function $\ddot{S}(q, N)$ matching
`EQ:IS_GCP_MEMO_WT` for squared radius `q : ℝ` (`0` when `q < 0` or `b(q) < a(q)`). -/
noncomputable def ismWeightedArea :
    {N : ℕ} → OrthotopeRoom N → (Fin N → ℂ) → (Fin N → ℂ) → ℝ → ℂ
  | 0, _, _, _, q => if q < 0 then 0 else 1
  | 1, R, γPos, γNeg, q =>
    if q < 0 then 0
    else if ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q <
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q then 0
    else ∑ m ∈ Finset.Icc
        (ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q)
        (ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q),
      reflWeight1D (γPos 0) (γNeg 0) m
  | N + 2, R, γPos, γNeg, q =>
    if q < 0 then 0
    else if ismUpperIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
        (R.receiver (Fin.last (N + 1))) q <
        ismLowerIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q then 0
    else ∑ m ∈ Finset.Icc
        (ismLowerIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q)
        (ismUpperIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q),
      ismWeightedArea (roomInit R) (Fin.init γPos) (Fin.init γNeg)
        (q - signedOffset1D (R.dim (Fin.last (N + 1)))
          (R.source (Fin.last (N + 1))) (R.receiver (Fin.last (N + 1))) m ^ 2) *
        reflWeight1D (γPos (Fin.last (N + 1))) (γNeg (Fin.last (N + 1))) m

/-- Negative squared radius yields zero in `ismWeightedArea`. -/
@[simp] theorem ismWeightedArea_of_neg :
    ∀ {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ) {q : ℝ},
      q < 0 → ismWeightedArea R γPos γNeg q = 0
  | 0, _, _, _, _, hq => by dsimp [ismWeightedArea]; simp [hq]
  | 1, _, _, _, _, hq => by dsimp [ismWeightedArea]; simp [hq]
  | _ + 2, _, _, _, _, hq => by dsimp [ismWeightedArea]; simp [hq]

/-- Zero-dimensional evaluation of `ismWeightedArea` for `0 ≤ q`. -/
@[simp] theorem ismWeightedArea_zero_dim (R : OrthotopeRoom 0) (γPos γNeg : Fin 0 → ℂ)
    {q : ℝ} (hq : 0 ≤ q) : ismWeightedArea R γPos γNeg q = 1 := by
  dsimp [ismWeightedArea]; simp [hq.not_gt]

/-- One-dimensional evaluation of `ismWeightedArea` for `0 ≤ q`. -/
theorem ismWeightedArea_one (R : OrthotopeRoom 1) (γPos γNeg : Fin 1 → ℂ)
    {q : ℝ} (hq : 0 ≤ q) :
    ismWeightedArea R γPos γNeg q =
      ∑ m ∈ Finset.Icc
          (ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q)
          (ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q),
        reflWeight1D (γPos 0) (γNeg 0) m := by
  dsimp [ismWeightedArea]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.not_gt]
  split_ifs with hlt
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]
  · rfl

/-- Recursive slice identity for `ismWeightedArea` in `N + 1` dimensions when `0 ≤ q`. -/
theorem ismWeightedArea_succ :
    ∀ {N : ℕ} (R : OrthotopeRoom (N + 1)) (γPos γNeg : Fin (N + 1) → ℂ) {q : ℝ}, 0 ≤ q →
      ismWeightedArea R γPos γNeg q =
        ∑ m ∈ Finset.Icc
            (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
              (R.receiver (Fin.last N)) q)
            (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
              (R.receiver (Fin.last N)) q),
          ismWeightedArea (roomInit R) (Fin.init γPos) (Fin.init γNeg)
            (q - signedOffset1D (R.dim (Fin.last N))
              (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2) *
            reflWeight1D (γPos (Fin.last N)) (γNeg (Fin.last N)) m
  | 0, R, γPos, γNeg, q, hq => by
    rw [ismWeightedArea_one R γPos γNeg hq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : 0 ≤ q - signedOffset1D (R.dim (Fin.last 0)) (R.source (Fin.last 0))
        (R.receiver (Fin.last 0)) m ^ 2 :=
      sub_nonneg.mpr ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last 0))
        (R.source_mem (Fin.last 0)) hq).mp hm)
    rw [ismWeightedArea_zero_dim (roomInit R) _ _ hsub, one_mul]
    rfl
  | N + 1, R, γPos, γNeg, q, hq => by
    dsimp [ismWeightedArea]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.not_gt]
    split_ifs with hlt
    · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]
    · rfl

/-- Exact equivalence between `ismWeightedArea R γPos γNeg q` and the reflection-weighted lattice
sum over `ismBall R (Real.sqrt q)` for `0 ≤ q`. -/
theorem ismWeightedArea_eq_sum_ismBall :
    ∀ {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ) {q : ℝ}, 0 ≤ q →
      ismWeightedArea R γPos γNeg q =
        ∑ ν ∈ ismBall R (Real.sqrt q), reflWeight γPos γNeg ν
  | 0, R, γPos, γNeg, q, hq => by
    rw [ismWeightedArea_zero_dim R γPos γNeg hq]
    have huniv : ismBall R (Real.sqrt q) = Finset.univ := by
      ext ν
      have h0 : imageDist R.dim R.source R.receiver ν = 0 :=
        sq_eq_zero_iff.mp (by simp [imageDist_sq])
      rw [mem_ismBall_iff, h0]
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Real.sqrt_nonneg q⟩
    rw [huniv, Finset.univ_unique, Finset.sum_singleton, reflWeight_zero_dim]
  | N + 1, R, γPos, γNeg, q, hq => by
    rw [ismWeightedArea_succ R γPos γNeg hq,
      sum_ismBall_succ R (Real.sqrt_nonneg q) (reflWeight γPos γNeg), Real.sq_sqrt hq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : 0 ≤ q - signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) m ^ 2 :=
      sub_nonneg.mpr ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N))
        (R.source_mem (Fin.last N)) hq).mp hm)
    rw [ismWeightedArea_eq_sum_ismBall (roomInit R) (Fin.init γPos) (Fin.init γNeg) hsub,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν' _ ↦ (reflWeight_snoc γPos γNeg ν' m).symm

/-- Specialization to unit wall-reflection coefficients: `ismWeightedArea R 1 1 q` equals the
unweighted area count `(ismArea R q : ℂ)`. -/
theorem ismWeightedArea_ones {N : ℕ} (R : OrthotopeRoom N) (q : ℝ) :
    ismWeightedArea R (fun _ ↦ 1) (fun _ ↦ 1) q = (ismArea R q : ℂ) := by
  by_cases hq : q < 0
  · simp [ismWeightedArea_of_neg R _ _ hq, ismArea_of_neg R hq]
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    rw [ismWeightedArea_eq_sum_ismBall R _ _ hq0, ismArea_eq_ismCount_sqrt R hq0, ismCount_def]
    simp

/-- Nonnegative real reflection coefficients yield a nonnegative real `ismWeightedArea`. -/
theorem ismWeightedArea_nonneg {N : ℕ} (R : OrthotopeRoom N) {γPos γNeg : Fin N → ℝ}
    (hPos : ∀ n, 0 ≤ γPos n) (hNeg : ∀ n, 0 ≤ γNeg n) (q : ℝ) :
    0 ≤ (ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q).re ∧
      (ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q).im = 0 := by
  by_cases hq : q < 0
  · simp [ismWeightedArea_of_neg R _ _ hq]
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    rw [ismWeightedArea_eq_sum_ismBall R _ _ hq0, Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_nonneg fun ν _ ↦ (reflWeight_nonneg hPos hNeg ν).1,
      Finset.sum_eq_zero fun ν _ ↦ (reflWeight_nonneg hPos hNeg ν).2⟩

/-- Radial shell identity for `0 ≤ q₁ ≤ q₂`: `ismWeightedArea q₂ - ismWeightedArea q₁` equals the
reflection-weighted sum over the spherical shell `ismBall (√q₂) \ ismBall (√q₁)`. -/
theorem ismWeightedArea_sub_eq_sum_shell {N : ℕ} (R : OrthotopeRoom N)
    (γPos γNeg : Fin N → ℂ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    ismWeightedArea R γPos γNeg q₂ - ismWeightedArea R γPos γNeg q₁ =
      ∑ ν ∈ ismBall R (Real.sqrt q₂) \ ismBall R (Real.sqrt q₁), reflWeight γPos γNeg ν := by
  rw [ismWeightedArea_eq_sum_ismBall R γPos γNeg (hq₁.trans hq₁₂),
    ismWeightedArea_eq_sum_ismBall R γPos γNeg hq₁,
    Finset.sum_sdiff_eq_sub (ismBall_mono R (Real.sqrt_le_sqrt hq₁₂))]

/-- Monotonicity of `ismWeightedArea` for nonnegative real reflection coefficients when
`0 ≤ q₁ ≤ q₂`. -/
theorem ismWeightedArea_sub_nonneg {N : ℕ} (R : OrthotopeRoom N) {γPos γNeg : Fin N → ℝ}
    (hPos : ∀ n, 0 ≤ γPos n) (hNeg : ∀ n, 0 ≤ γNeg n) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    0 ≤ (ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q₂ -
        ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q₁).re ∧
      (ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q₂ -
        ismWeightedArea R (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) q₁).im = 0 := by
  rw [ismWeightedArea_sub_eq_sum_shell R _ _ hq₁ hq₁₂, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun ν _ ↦ (reflWeight_nonneg hPos hNeg ν).1,
    Finset.sum_eq_zero fun ν _ ↦ (reflWeight_nonneg hPos hNeg ν).2⟩

end WeightedVolume

/-! ### Analytic 1D Closed-Form Geometric Series -/

section AnalyticOneDimClosedForm

private lemma reflWeight1D_neg (γPos γNeg : ℂ) (m : ℤ) :
    reflWeight1D γPos γNeg (-m) = reflWeight1D γNeg γPos m := by
  rw [reflWeight1D_def, reflWeight1D_def, negWallCount_eq_posWallCount_neg,
    negWallCount_eq_posWallCount_neg, neg_neg, mul_comm]

private lemma ceil_abs_half_nat_even (k : ℕ) :
    (Int.ceil |((2 * k : ℕ) : ℝ) / 2|).toNat = k := by
  have hval : |((2 * k : ℕ) : ℝ) / 2| = (k : ℝ) := by
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), abs_of_nonneg (Nat.cast_nonneg k)]
  rw [hval, Int.ceil_natCast, Int.toNat_natCast]

private lemma ceil_abs_half_nat_odd (k : ℕ) :
    (Int.ceil |((2 * k + 1 : ℕ) : ℝ) / 2|).toNat = k + 1 := by
  have hval : |((2 * k + 1 : ℕ) : ℝ) / 2| = (k : ℝ) + 1 / 2 := by
    have hnonneg : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) / 2 := by positivity
    rw [abs_of_nonneg hnonneg]; push_cast; ring
  have hceil : Int.ceil ((k : ℝ) + 1 / 2) = ((k + 1 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [hval, hceil, Int.toNat_natCast]

private lemma ceil_abs_half_nat_succ (n : ℕ) :
    (Int.ceil |((n : ℝ) + 1) / 2|).toNat = (Int.ceil |((n + 1 : ℕ) : ℝ) / 2|).toNat := by
  push_cast; rfl

private lemma sum_Icc_zero_reflWeight1D (γPos γNeg : ℂ) (hγ : γPos * γNeg ≠ 1) (B : ℕ) :
    ∑ m ∈ Finset.Icc (0 : ℤ) (B : ℤ), reflWeight1D γPos γNeg m =
      ((1 - (γPos * γNeg) ^ (Int.ceil |((B : ℝ) + 1) / 2|).toNat) +
        (1 - (γPos * γNeg) ^ (Int.ceil |(B : ℝ) / 2|).toNat) * γPos) /
          (1 - γPos * γNeg) := by
  have h1γ : 1 - γPos * γNeg ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction B with
  | zero =>
    have hc1 : (Int.ceil |((0 : ℝ) + 1) / 2|).toNat = 1 := by
      simpa using ceil_abs_half_nat_odd 0
    have hc0 : (Int.ceil |(0 : ℝ) / 2|).toNat = 0 := by simp
    rw [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton, reflWeight1D_zero]
    push_cast
    rw [hc1, hc0]
    simp [div_self h1γ]
  | succ B ih =>
    have hinsert : Finset.Icc (0 : ℤ) ((B + 1 : ℕ) : ℤ) =
        insert ((B + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (B : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : ((B + 1 : ℕ) : ℤ) ∉ Finset.Icc (0 : ℤ) (B : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hinsert, Finset.sum_insert hnotmem, ih, ceil_abs_half_nat_succ B,
      ceil_abs_half_nat_succ (B + 1)]
    rcases Nat.even_or_odd' B with ⟨k, rfl | rfl⟩
    · have hB1 : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
      have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hB1, reflWeight1D_two_mul_add_one, ceil_abs_half_nat_even, ceil_abs_half_nat_odd,
        h2k2, ceil_abs_half_nat_even]
      field_simp [h1γ]; ring
    · have hB1 : ((2 * k + 1 + 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hB1, reflWeight1D_two_mul, ceil_abs_half_nat_odd, h2k2,
        ceil_abs_half_nat_even, ceil_abs_half_nat_odd]
      field_simp [h1γ]; ring

private lemma sum_Icc_neg_zero_reflWeight1D (γPos γNeg : ℂ) (hγ : γPos * γNeg ≠ 1) (A : ℕ) :
    ∑ m ∈ Finset.Icc (-(A : ℤ)) 0, reflWeight1D γPos γNeg m =
      ((1 - (γPos * γNeg) ^ (Int.ceil |((-(A : ℤ) : ℝ) - 1) / 2|).toNat) +
        (1 - (γPos * γNeg) ^ (Int.ceil |(-(A : ℤ) : ℝ) / 2|).toNat) * γNeg) /
          (1 - γPos * γNeg) := by
  have hbij :
      ∑ m ∈ Finset.Icc (-(A : ℤ)) 0, reflWeight1D γPos γNeg m =
        ∑ n ∈ Finset.Icc (0 : ℤ) (A : ℤ), reflWeight1D γNeg γPos n := by
    refine Finset.sum_bij (fun m _ ↦ -m)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨-n, by rw [Finset.mem_Icc] at hn ⊢; omega, by omega⟩)
      (fun m _ ↦ by rw [reflWeight1D_neg])
  rw [hbij, sum_Icc_zero_reflWeight1D γNeg γPos (by rwa [mul_comm]) A, mul_comm γNeg γPos]
  have ha1 : |((-(A : ℤ) : ℝ) - 1) / 2| = |((A : ℝ) + 1) / 2| := by
    rw [← abs_neg]; congr 1; push_cast; ring
  have ha2 : |(-(A : ℤ) : ℝ) / 2| = |(A : ℝ) / 2| := by
    rw [← abs_neg]; congr 1; push_cast; ring
  rw [ha1, ha2]

/-- Analytic 1D geometric-series closed form (`EQ:IS_GCP_MEMO_WT_REFL_BASE`) for
`ismWeightedArea R γPos γNeg q` when `0 ≤ q`, `a(q) ≤ b(q)`, and `γPos 0 * γNeg 0 ≠ 1`. -/
theorem ismWeightedArea_one_closed (R : OrthotopeRoom 1) (γPos γNeg : Fin 1 → ℂ)
    {q : ℝ} (hq : 0 ≤ q)
    (hab : ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q ≤
      ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q)
    (hγ : γPos 0 * γNeg 0 ≠ 1) :
    let a := ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q
    let b := ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q
    let γ := γPos 0 * γNeg 0
    ismWeightedArea R γPos γNeg q =
      ((1 - γ ^ (Int.ceil |((b : ℝ) + 1) / 2|).toNat +
          (1 - γ ^ (Int.ceil |(b : ℝ) / 2|).toNat) * γPos 0) / (1 - γ)) +
        ((1 - γ ^ (Int.ceil |((a : ℝ) - 1) / 2|).toNat +
          (1 - γ ^ (Int.ceil |(a : ℝ) / 2|).toNat) * γNeg 0) / (1 - γ)) - 1 := by
  dsimp only
  set a := ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q
  set b := ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q
  obtain ⟨ha0, hb0⟩ := zero_mem_ismBounds (R.dim_pos 0) (R.source_mem 0) (R.receiver_mem 0) hab
  obtain ⟨A, hA⟩ : ∃ A : ℕ, a = -(A : ℤ) := ⟨(-a).toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, b = (B : ℤ) := ⟨b.toNat, by omega⟩
  rw [ismWeightedArea_one R γPos γNeg hq]
  have hsplit :
      ∑ m ∈ Finset.Icc a b, reflWeight1D (γPos 0) (γNeg 0) m =
        (∑ m ∈ Finset.Icc (0 : ℤ) b, reflWeight1D (γPos 0) (γNeg 0) m) +
          (∑ m ∈ Finset.Icc a 0, reflWeight1D (γPos 0) (γNeg 0) m) - 1 := by
    have h1 : Finset.Icc a b = Finset.Icc a 0 ∪ Finset.Icc 1 b := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc a 0) (Finset.Icc 1 b) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h2 : Finset.Icc (0 : ℤ) b = insert 0 (Finset.Icc 1 b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0not : (0 : ℤ) ∉ Finset.Icc 1 b := by simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_union hdisj, h2, Finset.sum_insert h0not, reflWeight1D_zero]
    ring
  rw [hsplit, hB, hA, sum_Icc_zero_reflWeight1D (γPos 0) (γNeg 0) hγ B,
    sum_Icc_neg_zero_reflWeight1D (γPos 0) (γNeg 0) hγ A]
  push_cast
  rfl

/-- On the first coordinate axis of `fig4Room` (`ℓ = 5, s = 1, r = 2`), the lower summation index
at squared radius `q = 4` is `0`. -/
theorem ismLowerIdx_fig4Room_axis0_four :
    ismLowerIdx ((roomInit (roomInit fig4Room)).dim 0)
      ((roomInit (roomInit fig4Room)).source 0)
      ((roomInit (roomInit fig4Room)).receiver 0) 4 = 0 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ismLowerIdx_def, lowerBoundG_def, roomInit_dim, roomInit_source, roomInit_receiver,
    fig4Room_dim, fig4Room_source, fig4Room_receiver, hsq]
  norm_num [Int.ceil_eq_iff]

/-- On the first coordinate axis of `fig4Room` (`ℓ = 5, s = 1, r = 2`), the upper summation index
at squared radius `q = 4` is `1`. -/
theorem ismUpperIdx_fig4Room_axis0_four :
    ismUpperIdx ((roomInit (roomInit fig4Room)).dim 0)
      ((roomInit (roomInit fig4Room)).source 0)
      ((roomInit (roomInit fig4Room)).receiver 0) 4 = 1 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ismUpperIdx_def, upperBoundG_def, roomInit_dim, roomInit_source, roomInit_receiver,
    fig4Room_dim, fig4Room_source, fig4Room_receiver, hsq]
  norm_num [Int.floor_eq_iff]

/-- Concrete 1D closed-form check on `roomInit (roomInit fig4Room)` with Fig. 4 first-axis
reflection coefficients `Γ₊ = 0.93`, `Γ₋ = 0.72` at `q = 4`: `ismWeightedArea` equals `1.93`. -/
theorem ismWeightedArea_fig4Room_axis0_four :
    ismWeightedArea (roomInit (roomInit fig4Room))
      (fun _ ↦ (93 / 100 : ℂ)) (fun _ ↦ (72 / 100 : ℂ)) 4 = 193 / 100 := by
  have hab :
      ismLowerIdx ((roomInit (roomInit fig4Room)).dim 0)
        ((roomInit (roomInit fig4Room)).source 0)
        ((roomInit (roomInit fig4Room)).receiver 0) 4 ≤
      ismUpperIdx ((roomInit (roomInit fig4Room)).dim 0)
        ((roomInit (roomInit fig4Room)).source 0)
        ((roomInit (roomInit fig4Room)).receiver 0) 4 := by
    rw [ismLowerIdx_fig4Room_axis0_four, ismUpperIdx_fig4Room_axis0_four]
    decide
  rw [ismWeightedArea_one_closed _ _ _ (by norm_num) hab (by norm_num),
    ismLowerIdx_fig4Room_axis0_four, ismUpperIdx_fig4Room_axis0_four]
  have hc1 : (Int.ceil |(((1 : ℤ) : ℝ) + 1) / 2|).toNat = 1 := by norm_num [Int.ceil_eq_iff]
  have hc2 : (Int.ceil |((1 : ℤ) : ℝ) / 2|).toNat = 1 := by norm_num [Int.ceil_eq_iff]
  have hc3 : (Int.ceil |(((0 : ℤ) : ℝ) - 1) / 2|).toNat = 1 := by norm_num [Int.ceil_eq_iff]
  have hc4 : (Int.ceil |((0 : ℤ) : ℝ) / 2|).toNat = 0 := by norm_num
  rw [hc1, hc2, hc3, hc4]
  norm_num

end AnalyticOneDimClosedForm

/-! ### Integer Orthotope Rooms, Sparse Reflection Kernels, and DFT Convolution -/

section IntegerRoomConvolution

/-- Integer-parameter $N$-dimensional orthotope room with positive integer side lengths
$\boldsymbol{\ell} \in \mathbb{Z}_{>0}^N$ and integer source/receiver coordinates
$\boldsymbol{s}, \boldsymbol{r} \in \mathbb{Z}^N$ satisfying $2 \lvert s_n \rvert,
2 \lvert r_n \rvert \le \ell_n$. -/
@[ext]
structure IntOrthotopeRoom (N : ℕ) where
  /-- Positive integer orthotope side lengths $\boldsymbol{\ell} \in \mathbb{Z}_{>0}^N$. -/
  dim : Fin N → ℤ
  /-- Integer source position $\boldsymbol{s} \in \mathbb{Z}^N$. -/
  source : Fin N → ℤ
  /-- Integer receiver position $\boldsymbol{r} \in \mathbb{Z}^N$. -/
  receiver : Fin N → ℤ
  /-- Every integer orthotope side length is strictly positive. -/
  dim_pos : ∀ n : Fin N, 0 < dim n
  /-- Every source coordinate lies in $[-\ell_n / 2, \ell_n / 2]$. -/
  source_mem : ∀ n : Fin N, 2 * |source n| ≤ dim n
  /-- Every receiver coordinate lies in $[-\ell_n / 2, \ell_n / 2]$. -/
  receiver_mem : ∀ n : Fin N, 2 * |receiver n| ≤ dim n

/-- Canonical embedding of an `IntOrthotopeRoom N` into `OrthotopeRoom N`. -/
def IntOrthotopeRoom.toOrthotopeRoom {N : ℕ} (IR : IntOrthotopeRoom N) : OrthotopeRoom N where
  dim := WithLp.toLp 2 fun n ↦ (IR.dim n : ℝ)
  source := WithLp.toLp 2 fun n ↦ (IR.source n : ℝ)
  receiver := WithLp.toLp 2 fun n ↦ (IR.receiver n : ℝ)
  dim_pos n := Int.cast_pos.mpr (IR.dim_pos n)
  source_mem n := by
    have h : (2 * |IR.source n| : ℝ) ≤ (IR.dim n : ℝ) := by exact_mod_cast IR.source_mem n
    rw [Int.cast_abs] at h
    change |(IR.source n : ℝ)| ≤ (IR.dim n : ℝ) / 2
    linarith
  receiver_mem n := by
    have h : (2 * |IR.receiver n| : ℝ) ≤ (IR.dim n : ℝ) := by exact_mod_cast IR.receiver_mem n
    rw [Int.cast_abs] at h
    change |(IR.receiver n : ℝ)| ≤ (IR.dim n : ℝ) / 2
    linarith

@[simp] lemma IntOrthotopeRoom.toOrthotopeRoom_dim {N : ℕ} (IR : IntOrthotopeRoom N) (n : Fin N) :
    IR.toOrthotopeRoom.dim n = (IR.dim n : ℝ) := rfl

@[simp] lemma IntOrthotopeRoom.toOrthotopeRoom_source {N : ℕ} (IR : IntOrthotopeRoom N)
    (n : Fin N) : IR.toOrthotopeRoom.source n = (IR.source n : ℝ) := rfl

@[simp] lemma IntOrthotopeRoom.toOrthotopeRoom_receiver {N : ℕ} (IR : IntOrthotopeRoom N)
    (n : Fin N) : IR.toOrthotopeRoom.receiver n = (IR.receiver n : ℝ) := rfl

/-- Restriction of an `IntOrthotopeRoom (N + 1)` to its first $N$ coordinates. -/
def intRoomInit {N : ℕ} (IR : IntOrthotopeRoom (N + 1)) : IntOrthotopeRoom N where
  dim := Fin.init IR.dim
  source := Fin.init IR.source
  receiver := Fin.init IR.receiver
  dim_pos n := IR.dim_pos n.castSucc
  source_mem n := IR.source_mem n.castSucc
  receiver_mem n := IR.receiver_mem n.castSucc

/-- `intRoomInit` commutes with `IntOrthotopeRoom.toOrthotopeRoom`. -/
@[simp] lemma intRoomInit_toOrthotopeRoom {N : ℕ} (IR : IntOrthotopeRoom (N + 1)) :
    (intRoomInit IR).toOrthotopeRoom = roomInit IR.toOrthotopeRoom := by
  ext n <;> rfl

/-- Unit integer orthotope room with side lengths `1` and coincident source and receiver at `0`. -/
def intUnitOrthotopeRoom (N : ℕ) : IntOrthotopeRoom N where
  dim := fun _ ↦ 1
  source := fun _ ↦ 0
  receiver := fun _ ↦ 0
  dim_pos _ := zero_lt_one
  source_mem _ := by norm_num
  receiver_mem _ := by norm_num

/-- `intUnitOrthotopeRoom` embeds into `unitOrthotopeRoom`. -/
@[simp] lemma intUnitOrthotopeRoom_toOrthotopeRoom (N : ℕ) :
    (intUnitOrthotopeRoom N).toOrthotopeRoom = unitOrthotopeRoom N := by
  ext n <;> simp [intUnitOrthotopeRoom, IntOrthotopeRoom.toOrthotopeRoom]

/-- Integer one-dimensional signed offset $u(\ell, s, r, m) = \ell m + (-1)^m s - r$. -/
def intSignedOffset1D (ℓ s r m : ℤ) : ℤ := ℓ * m + Int.negOnePow m * s - r

lemma intSignedOffset1D_def (ℓ s r m : ℤ) :
    intSignedOffset1D ℓ s r m = ℓ * m + Int.negOnePow m * s - r := rfl

@[simp] lemma intSignedOffset1D_zero (ℓ s r : ℤ) : intSignedOffset1D ℓ s r 0 = s - r := by
  simp [intSignedOffset1D]

private lemma neg_one_pow_natAbs (m : ℤ) : (-1 : ℝ) ^ m.natAbs = (-1 : ℝ) ^ m := by
  rcases Int.natAbs_eq m with h | h
  · conv_rhs => rw [h]
    exact (zpow_natCast (-1 : ℝ) m.natAbs).symm
  · conv_rhs => rw [h, zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd m.natAbs with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]

/-- Real cast of `intSignedOffset1D` agrees with `signedOffset1D`. -/
@[simp] theorem intSignedOffset1D_cast (ℓ s r m : ℤ) :
    (intSignedOffset1D ℓ s r m : ℝ) = signedOffset1D (ℓ : ℝ) (s : ℝ) (r : ℝ) m := by
  simp [intSignedOffset1D_def, signedOffset1D_def, reflectedCoord1D_def, neg_one_pow_natAbs]

private lemma abs_le_add_one_of_sq_le {ℓ s r m : ℤ} {S : ℕ}
    (hℓ : 0 < ℓ) (hs : 2 * |s| ≤ ℓ) (hr : 2 * |r| ≤ ℓ)
    (hsq : intSignedOffset1D ℓ s r m ^ 2 ≤ ((S ^ 2 : ℕ) : ℤ)) :
    |m| ≤ (S : ℤ) + 1 := by
  have habs_u : |intSignedOffset1D ℓ s r m| ≤ (S : ℤ) := by
    have h1 : (intSignedOffset1D ℓ s r m).natAbs ^ 2 ≤ S ^ 2 := by
      have h2 : ((intSignedOffset1D ℓ s r m).natAbs ^ 2 : ℤ) ≤ ((S ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq]; exact hsq
      exact Int.ofNat_le.mp h2
    have h2 : (intSignedOffset1D ℓ s r m).natAbs ≤ S :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
    have hcast : |intSignedOffset1D ℓ s r m| = ((intSignedOffset1D ℓ s r m).natAbs : ℤ) :=
      Int.abs_eq_natAbs _
    omega
  have hdecomp : ℓ * m = intSignedOffset1D ℓ s r m + r - Int.negOnePow m * s := by
    rw [intSignedOffset1D_def]; ring
  have hneg1 : |Int.negOnePow m * s| = |s| := by
    rw [abs_mul, Int.abs_negOnePow, one_mul]
  have hmul_le : ℓ * |m| ≤ ℓ * ((S : ℤ) + 1) := by
    have h1 : |ℓ * m| ≤ |intSignedOffset1D ℓ s r m| + |r| + |s| := by
      rw [hdecomp]
      have ha := abs_sub (intSignedOffset1D ℓ s r m + r) (Int.negOnePow m * s)
      have hb := abs_add_le (intSignedOffset1D ℓ s r m) r
      linarith
    rw [abs_mul, abs_of_pos hℓ] at h1
    have hS : (S : ℤ) ≤ ℓ * (S : ℤ) := by nlinarith
    nlinarith
  nlinarith

private lemma abs_le_sqrt_add_one_of_sq_eq {ℓ s r m : ℤ} {τ : ℕ}
    (hℓ : 0 < ℓ) (hs : 2 * |s| ≤ ℓ) (hr : 2 * |r| ≤ ℓ)
    (hsq : intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ)) :
    |m| ≤ (Nat.sqrt τ : ℤ) + 1 := by
  refine abs_le_add_one_of_sq_le hℓ hs hr ?_
  have hnat : (intSignedOffset1D ℓ s r m).natAbs ^ 2 = τ :=
    Int.ofNat.inj (by simpa [Int.natAbs_sq] using hsq)
  have h1 : (((intSignedOffset1D ℓ s r m).natAbs ^ 2 : ℕ) : ℤ) ≤ ((Nat.sqrt τ ^ 2 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_left (Nat.le_sqrt'.mpr (le_of_eq hnat)) 2)
  rwa [Nat.cast_pow, Int.natAbs_sq] at h1

/-- Positive-half reflection-weighted squared-offset kernel $\bar{f}(\tau, N)$, summing
`reflWeight1D γPos γNeg m` over $m \ge 0$ with `intSignedOffset1D ℓ s r m ^ 2 = τ`. -/
noncomputable def posReflKernel (ℓ s r : ℤ) (γPos γNeg : ℂ) (τ : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc (0 : ℤ) ((Nat.sqrt τ : ℤ) + 1)).filter
      (fun m ↦ intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ)),
    reflWeight1D γPos γNeg m

/-- Negative-half reflection-weighted squared-offset kernel $\underline{f}(\tau, N)$, summing
`reflWeight1D γPos γNeg m` over $m < 0$ with `intSignedOffset1D ℓ s r m ^ 2 = τ`. -/
noncomputable def negReflKernel (ℓ s r : ℤ) (γPos γNeg : ℂ) (τ : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc (-((Nat.sqrt τ : ℤ) + 1)) (-1)).filter
      (fun m ↦ intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ)),
    reflWeight1D γPos γNeg m

/-- When a unique `m ≥ 0` satisfies `intSignedOffset1D ℓ s r m ^ 2 = τ`, `posReflKernel` evaluates
to `reflWeight1D γPos γNeg m`. -/
theorem posReflKernel_eq_reflWeight1D_of_unique {ℓ s r m : ℤ} {τ : ℕ}
    (γPos γNeg : ℂ) (hℓ : 0 < ℓ) (hs : 2 * |s| ≤ ℓ) (hr : 2 * |r| ≤ ℓ)
    (hm0 : 0 ≤ m) (hsq : intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ))
    (huniq : ∀ m' : ℤ, 0 ≤ m' → intSignedOffset1D ℓ s r m' ^ 2 = (τ : ℤ) → m' = m) :
    posReflKernel ℓ s r γPos γNeg τ = reflWeight1D γPos γNeg m := by
  refine Finset.sum_eq_single m
    (fun m' hm' hne ↦ absurd (huniq m' (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
      (Finset.mem_filter.mp hm').2) hne)
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0,
      (abs_le.mp (abs_le_sqrt_add_one_of_sq_eq hℓ hs hr hsq)).2⟩, hsq⟩) hnot)

/-- When no `m ≥ 0` satisfies `intSignedOffset1D ℓ s r m ^ 2 = τ`, `posReflKernel` is `0`. -/
theorem posReflKernel_eq_zero_of_none {ℓ s r : ℤ} {τ : ℕ} (γPos γNeg : ℂ)
    (hnone : ∀ m : ℤ, 0 ≤ m → intSignedOffset1D ℓ s r m ^ 2 ≠ (τ : ℤ)) :
    posReflKernel ℓ s r γPos γNeg τ = 0 :=
  Finset.sum_eq_zero fun m hm ↦ absurd (Finset.mem_filter.mp hm).2
    (hnone m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)

/-- When a unique `m < 0` satisfies `intSignedOffset1D ℓ s r m ^ 2 = τ`, `negReflKernel` evaluates
to `reflWeight1D γPos γNeg m`. -/
theorem negReflKernel_eq_reflWeight1D_of_unique {ℓ s r m : ℤ} {τ : ℕ}
    (γPos γNeg : ℂ) (hℓ : 0 < ℓ) (hs : 2 * |s| ≤ ℓ) (hr : 2 * |r| ≤ ℓ)
    (hm0 : m < 0) (hsq : intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ))
    (huniq : ∀ m' : ℤ, m' < 0 → intSignedOffset1D ℓ s r m' ^ 2 = (τ : ℤ) → m' = m) :
    negReflKernel ℓ s r γPos γNeg τ = reflWeight1D γPos γNeg m := by
  refine Finset.sum_eq_single m
    (fun m' hm' hne ↦ absurd (huniq m' (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2; omega)
      (Finset.mem_filter.mp hm').2) hne)
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(abs_le.mp (abs_le_sqrt_add_one_of_sq_eq hℓ hs hr hsq)).1, by omega⟩, hsq⟩) hnot)

/-- When no `m < 0` satisfies `intSignedOffset1D ℓ s r m ^ 2 = τ`, `negReflKernel` is `0`. -/
theorem negReflKernel_eq_zero_of_none {ℓ s r : ℤ} {τ : ℕ} (γPos γNeg : ℂ)
    (hnone : ∀ m : ℤ, m < 0 → intSignedOffset1D ℓ s r m ^ 2 ≠ (τ : ℤ)) :
    negReflKernel ℓ s r γPos γNeg τ = 0 :=
  Finset.sum_eq_zero fun m hm ↦ absurd (Finset.mem_filter.mp hm).2
    (hnone m (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega))

private lemma posReflKernel_add_negReflKernel {ℓ s r : ℤ} {τ : ℕ} {B : ℤ}
    (γPos γNeg : ℂ) (hℓ : 0 < ℓ) (hs : 2 * |s| ≤ ℓ) (hr : 2 * |r| ≤ ℓ)
    (hB : (Nat.sqrt τ : ℤ) + 1 ≤ B) :
    posReflKernel ℓ s r γPos γNeg τ + negReflKernel ℓ s r γPos γNeg τ =
      ∑ m ∈ (Finset.Icc (-B) B).filter
          (fun m ↦ intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ)),
        reflWeight1D γPos γNeg m := by
  rw [posReflKernel, negReflKernel, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have hpos :
      ∑ m ∈ Finset.Icc (0 : ℤ) ((Nat.sqrt τ : ℤ) + 1),
        (if intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ) then reflWeight1D γPos γNeg m else 0) =
      ∑ m ∈ Finset.Icc (0 : ℤ) B,
        (if intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ) then reflWeight1D γPos γNeg m else 0) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun m hm hm_not ↦ ?_
    refine ite_eq_right_iff.mpr fun hsq ↦ absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (abs_le.mp (abs_le_sqrt_add_one_of_sq_eq hℓ hs hr hsq)).2⟩) hm_not
  have hneg :
      ∑ m ∈ Finset.Icc (-((Nat.sqrt τ : ℤ) + 1)) (-1),
        (if intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ) then reflWeight1D γPos γNeg m else 0) =
      ∑ m ∈ Finset.Icc (-B) (-1),
        (if intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ) then reflWeight1D γPos γNeg m else 0) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun m hm hm_not ↦ ?_
    refine ite_eq_right_iff.mpr fun hsq ↦ absurd (Finset.mem_Icc.mpr
      ⟨(abs_le.mp (abs_le_sqrt_add_one_of_sq_eq hℓ hs hr hsq)).1,
        (Finset.mem_Icc.mp hm).2⟩) hm_not
  have hunion : Finset.Icc (-B) B = Finset.Icc (0 : ℤ) B ∪ Finset.Icc (-B) (-1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) B) (Finset.Icc (-B) (-1)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  rw [hpos, hneg, hunion, Finset.sum_union hdisj]

/-- Sparse reflection-kernel convolution identity (`EQ:IS_GCP_MEMO_WT_REFL_CONV`) on
`IntOrthotopeRoom (N + 1)` for `q ≤ k ^ 2`. -/
theorem ismWeightedArea_succ_eq_conv {N : ℕ} (IR : IntOrthotopeRoom (N + 1))
    (γPos γNeg : Fin (N + 1) → ℂ) {q k : ℕ} (hqk : q ≤ k ^ 2) :
    ismWeightedArea IR.toOrthotopeRoom γPos γNeg (q : ℝ) =
      ∑ τ ∈ Finset.Icc 0 (k ^ 2),
        (posReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ +
          negReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ) *
          ismWeightedArea (roomInit IR.toOrthotopeRoom) (Fin.init γPos) (Fin.init γNeg)
            ((q : ℝ) - (τ : ℝ)) := by
  rw [ismWeightedArea_succ IR.toOrthotopeRoom γPos γNeg (Nat.cast_nonneg q)]
  simp only [IntOrthotopeRoom.toOrthotopeRoom_dim, IntOrthotopeRoom.toOrthotopeRoom_source,
    IntOrthotopeRoom.toOrthotopeRoom_receiver]
  set ℓ := IR.dim (Fin.last N); set s := IR.source (Fin.last N)
  set r := IR.receiver (Fin.last N); set B : ℤ := (k : ℤ) + 1
  have hℓ : 0 < ℓ := IR.dim_pos (Fin.last N)
  have hs : 2 * |s| ≤ ℓ := IR.source_mem (Fin.last N)
  have hr : 2 * |r| ≤ ℓ := IR.receiver_mem (Fin.last N)
  have hℓR : 0 < (ℓ : ℝ) := Int.cast_pos.mpr hℓ
  have hsR : |(s : ℝ)| ≤ (ℓ : ℝ) / 2 := by
    rw [← Int.cast_abs]; have h : (2 * |s| : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hs
    linarith
  have hsub :
      Finset.Icc (ismLowerIdx (ℓ : ℝ) (s : ℝ) (r : ℝ) (q : ℝ))
          (ismUpperIdx (ℓ : ℝ) (s : ℝ) (r : ℝ) (q : ℝ)) ⊆ Finset.Icc (-B) B := by
    intro m hm
    have hsq : signedOffset1D (ℓ : ℝ) (s : ℝ) (r : ℝ) m ^ 2 ≤ (q : ℝ) :=
      (mem_Icc_ismBounds_iff_sq hℓR hsR (Nat.cast_nonneg q)).mp hm
    rw [← intSignedOffset1D_cast] at hsq
    have hsqQ : intSignedOffset1D ℓ s r m ^ 2 ≤ (q : ℤ) := by exact_mod_cast hsq
    exact Finset.mem_Icc.mpr (abs_le.mp
      (abs_le_add_one_of_sq_le hℓ hs hr (hsqQ.trans (Int.ofNat_le.mpr hqk))))
  rw [Finset.sum_subset hsub (fun m _ hm_not ↦ by
    have hlt : (q : ℝ) < signedOffset1D (ℓ : ℝ) (s : ℝ) (r : ℝ) m ^ 2 :=
      lt_of_not_ge fun hle ↦ hm_not ((mem_Icc_ismBounds_iff_sq hℓR hsR (Nat.cast_nonneg q)).mpr hle)
    rw [ismWeightedArea_of_neg (roomInit IR.toOrthotopeRoom) _ _ (sub_neg.mpr hlt), zero_mul])]
  let M : ℕ :=
    max (k ^ 2) ((Finset.Icc (-B) B).sup fun m ↦ (intSignedOffset1D ℓ s r m).natAbs ^ 2)
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc (-B) B) (t := Finset.Icc 0 M)
    (g := fun m : ℤ ↦ (intSignedOffset1D ℓ s r m).natAbs ^ 2)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.le_sup (f := fun j : ℤ ↦ (intSignedOffset1D ℓ s r j).natAbs ^ 2) hm).trans
        (le_max_right _ _)⟩)]
  have hpred : ∀ (m : ℤ) (τ : ℕ),
      (intSignedOffset1D ℓ s r m).natAbs ^ 2 = τ ↔ intSignedOffset1D ℓ s r m ^ 2 = (τ : ℤ) :=
    fun m τ ↦ by rw [← Int.ofNat_inj, Nat.cast_pow, Int.natAbs_sq]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _))
      fun τ hτ hτ_not ↦ ?_).symm.trans (Finset.sum_congr rfl fun τ hτ ↦ ?_)
  · rw [Finset.mem_Icc] at hτ hτ_not
    have hlt : (q : ℝ) < (τ : ℝ) := by exact_mod_cast (show q < τ by omega)
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsq_real : signedOffset1D (ℓ : ℝ) (s : ℝ) (r : ℝ) m ^ 2 = (τ : ℝ) := by
      rw [← intSignedOffset1D_cast]; exact_mod_cast (hpred m τ).mp (Finset.mem_filter.mp hm).2
    rw [hsq_real, ismWeightedArea_of_neg (roomInit IR.toOrthotopeRoom) _ _ (sub_neg.mpr hlt),
      zero_mul]
  · have hτk : (Nat.sqrt τ : ℤ) + 1 ≤ B := by
      have hsk : Nat.sqrt τ ≤ k :=
        (Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hτ).2).trans (by rw [Nat.sqrt_eq'])
      dsimp only [B]; omega
    rw [posReflKernel_add_negReflKernel _ _ hℓ hs hr hτk, Finset.sum_mul,
      Finset.filter_congr (fun m _ ↦ hpred m τ)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsq_real : signedOffset1D (ℓ : ℝ) (s : ℝ) (r : ℝ) m ^ 2 = (τ : ℝ) := by
      rw [← intSignedOffset1D_cast]; exact_mod_cast (Finset.mem_filter.mp hm).2
    rw [hsq_real, mul_comm]

/-- Self-indexed sparse reflection-kernel convolution over `τ ∈ Finset.Icc 0 q` for `q : ℕ`. -/
theorem ismWeightedArea_succ_eq_sum_self {N : ℕ} (IR : IntOrthotopeRoom (N + 1))
    (γPos γNeg : Fin (N + 1) → ℂ) (q : ℕ) :
    ismWeightedArea IR.toOrthotopeRoom γPos γNeg (q : ℝ) =
      ∑ τ ∈ Finset.Icc 0 q,
        (posReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ +
          negReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ) *
          ismWeightedArea (roomInit IR.toOrthotopeRoom) (Fin.init γPos) (Fin.init γNeg)
            ((q - τ : ℕ) : ℝ) := by
  have hqq : q ≤ q ^ 2 := by nlinarith
  rw [ismWeightedArea_succ_eq_conv IR γPos γNeg hqq]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hqq) fun τ _ hτ_not ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun τ hτ ↦ ?_)
  · rw [Finset.mem_Icc] at hτ_not
    have hlt : (q : ℝ) < (τ : ℝ) := by exact_mod_cast (show q < τ by omega)
    rw [ismWeightedArea_of_neg (roomInit IR.toOrthotopeRoom) _ _ (sub_neg.mpr hlt), mul_zero]
  · rw [Nat.cast_sub (Finset.mem_Icc.mp hτ).2]

/-- Exact identification of `ismWeightedArea IR.toOrthotopeRoom γPos γNeg` with Mathlib's
`ℕ`-indexed additive discrete convolution (`DiscreteConvolution.addRingConvolution`). -/
theorem ismWeightedArea_eq_addRingConvolution {N : ℕ} (IR : IntOrthotopeRoom (N + 1))
    (γPos γNeg : Fin (N + 1) → ℂ) (q : ℕ) :
    ismWeightedArea IR.toOrthotopeRoom γPos γNeg (q : ℝ) =
      ((fun τ : ℕ ↦
          posReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ +
          negReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ) ⋆ᵣ₊
        (fun τ : ℕ ↦
          ismWeightedArea (roomInit IR.toOrthotopeRoom) (Fin.init γPos) (Fin.init γNeg)
            (τ : ℝ))) q := by
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
    ismWeightedArea_succ_eq_sum_self IR γPos γNeg q]
  symm
  refine Finset.sum_bij (fun ab _ ↦ ab.1)
    (fun ab hab ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      rw [Finset.mem_antidiagonal] at hab; omega⟩)
    (fun _ hab₁ _ hab₂ h ↦ Prod.ext h (by rw [Finset.mem_antidiagonal] at hab₁ hab₂; omega))
    (fun τ hτ ↦ ⟨(τ, q - τ), Finset.mem_antidiagonal.mpr (by
      rw [Finset.mem_Icc] at hτ; omega), rfl⟩)
    (fun ab hab ↦ by
      rw [Finset.mem_antidiagonal] at hab; rw [show ab.2 = q - ab.1 by omega])

/-- Single-step zero-padded DFT convolution theorem (`EQ:IS_GCP_COUNT_MEMO_CONV_FFT`) recovering
`ismWeightedArea IR.toOrthotopeRoom γPos γNeg q` for `q ≤ k ^ 2` when `L ≥ 2 * k ^ 2 + 1`. -/
theorem ismWeightedArea_cyclicConv_dft {N : ℕ} (IR : IntOrthotopeRoom (N + 1))
    (γPos γNeg : Fin (N + 1) → ℂ) {k q L : ℕ} [NeZero L]
    (hq : q ≤ k ^ 2) (hL : 2 * k ^ 2 + 1 ≤ L) :
    ZMod.dft.symm
      (ZMod.dft (zeroPad (k ^ 2) L fun τ ↦
          posReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ +
          negReflKernel (IR.dim (Fin.last N)) (IR.source (Fin.last N))
            (IR.receiver (Fin.last N)) (γPos (Fin.last N)) (γNeg (Fin.last N)) τ) *
        ZMod.dft (zeroPad (k ^ 2) L fun r ↦
          ismWeightedArea (roomInit IR.toOrthotopeRoom) (Fin.init γPos) (Fin.init γNeg)
            (r : ℝ)))
      (q : ZMod L) =
      ismWeightedArea IR.toOrthotopeRoom γPos γNeg (q : ℝ) := by
  rw [← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply,
    cyclicConv_zeroPad_eq_sum_of_le (by omega) _ _ hq hq,
    ismWeightedArea_succ_eq_sum_self IR γPos γNeg q]

end IntegerRoomConvolution

end Papers.arxiv_2606_04358
