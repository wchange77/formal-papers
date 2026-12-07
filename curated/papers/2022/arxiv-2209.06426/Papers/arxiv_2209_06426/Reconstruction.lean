module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06426.DiscontinuityDetection

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2209_06426.SlicesAndUSF

/-!
# Multi-Dimensional Unlimited Sampling: Input Reconstruction (Theorems 2 and 3)

Formalization of Section 5.1 and Appendix proof `Proofs/InputRecClean.tex` of `arXiv:2209.06426v1`:

1. **Discrete residual step formula & sign recovery (`Proofs/InputRecClean.tex:29-54`)**:
   exact ceiling-indexed representation `partialResidualMD_eq_sum_ceil`, two-sided lattice-sample
   residual identities, and the discrete Heaviside forward-difference shift identity.
2. **Constructive band-by-band reconstruction**:
   purely sample-driven coordinate-path offset recovery `reconstructRelInitConst`, recursive
   fold-window detection `detectFoldStartsFrom`, reflected negative-axis fold recovery, and
   `reconstructSamples` (`\label{eq:input_rec}`).
3. **Theorem 2 (`\label{th:input_rec}`) & continuous Nyquist corollary**:
   noiseless exact recovery `th_input_rec` of `f(V T k) - h M_0` on all of `ℤ^D`, and unique
   continuous-time recovery `th_input_rec_continuous` under the lattice Nyquist condition.
4. **Theorem 3 (`\label{th:noisy_input_rec}`) & asymptotic recovery**:
   exact noisy unwrapping probability lower bound `th_noisy_input_rec` on the zero-based sample box
   via Royen's Gaussian correlation inequality, `N = 1` verbatim denominator match
   `th_noisy_input_rec_N_one`, and convergence of the probability lower bound to `1` as tail
   sampling periods shrink for `D ≥ 3` (`tendsto_noisy_input_rec_prob_one`).
5. **One-based grid discrepancy & non-vacuity**:
   concrete counterexample `noisy_input_rec_one_based_grid_counterexample` to the literal 1-based
   sample box in `1script.tex:616`, and joint satisfiability witness
   `th_input_rec_and_noisy_nonvacuity` for Theorems 2 and 3.
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Discrete Residual Step Formula and Heaviside Identity -/

section DiscreteResidual

/-- Ceiling-indexed partial residual at sample index `k₁ ∈ ℤ` (`Proofs/InputRecClean.tex:29-35`). -/
theorem partialResidualMD_eq_sum_ceil {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    {B lam h T₀ : ℝ} (hT₀ : 0 < T₀) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin (D - 1) → ℤ) (R : ℕ) (k₁ : ℤ) :
    partialResidualMD V B lam h f b R ((k₁ : ℝ) * T₀) =
      h * ((bandInitConst V B lam h f b : ℝ) +
        ∑ r ∈ Finset.Icc 1 R,
          if ⌈foldTimeMD V B lam h f b r / T₀⌉ ≤ k₁
          then (foldSignMD V B lam h f b r : ℝ) else 0) := by
  rw [partialResidualMD_eq_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hiff : foldTimeMD V B lam h f b r ≤ (k₁ : ℝ) * T₀ ↔
      ⌈foldTimeMD V B lam h f b r / T₀⌉ ≤ k₁ := by
    rw [← div_le_iff₀ hT₀, Int.ceil_le]
  simp_rw [hiff]

/-- Nonnegative half-axis lattice residual formula (`Proofs/InputRecClean.tex:29-35`). -/
theorem moduloResidualMD_latticePoint_eq_sum_ceil_of_nonneg {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} (hT₀ : 0 < T 0) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {k : Fin D → ℤ} (hk₀ : 0 ≤ k 0) :
    let b := bandOfTail B (tailScaledVec T (tailIntCoords k))
    moduloResidualMD V B lam h f (latticePoint V T k) =
      h * ((bandInitConst V B lam h f b : ℝ) +
        ∑ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h f b),
          if ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ k 0
          then (foldSignMD V B lam h f b r : ℝ) else 0) := by
  intro b
  have hk_eq : k = joinIntCoords (k 0) (tailIntCoords k) := by
    simpa [headIntCoord_def] using (joinIntCoords_headIntCoord_tailIntCoords k).symm
  have hx₁ : 0 ≤ ((k 0 : ℝ) * T 0) := mul_nonneg (by exact_mod_cast hk₀) hT₀.le
  have hmem : tailScaledVec T (tailIntCoords k) ∈ rectBand B b :=
    mem_rectBand_bandOfTail hB_pos _
  rw [hk_eq, latticePoint_joinIntCoords, mul_comm (T 0),
    moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg hV hB_pos lam h f hx₁ hmem,
    partialResidualMD_eq_sum_ceil hT₀, joinIntCoords_apply_zero]

/-- Nonpositive half-axis lattice residual formula via first-coordinate reflection
(`Proofs/InputRecClean.tex:16,29-35`). -/
theorem moduloResidualMD_latticePoint_eq_sum_ceil_of_nonpos {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB_pos : 0 < B) {T : Fin D → ℝ} (hT₀ : 0 < T 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    {k : Fin D → ℤ} (hk₀ : k 0 ≤ 0) :
    let b := bandOfTail B (tailScaledVec T (tailIntCoords k))
    moduloResidualMD V B lam h f (latticePoint V T k) =
      h * ((bandInitConst V B lam h f b : ℝ) +
        ∑ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h (reflectFirst V f) b),
          if ⌈foldTimeMD V B lam h (reflectFirst V f) b r / T 0⌉ ≤ -k 0
          then (foldSignMD V B lam h (reflectFirst V f) b r : ℝ) else 0) := by
  intro b
  have hk_eq : k = joinIntCoords (k 0) (tailIntCoords k) := by
    simpa [headIntCoord_def] using (joinIntCoords_headIntCoord_tailIntCoords k).symm
  have hx₁ : ((k 0 : ℝ) * T 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk₀) hT₀.le
  have hmem : tailScaledVec T (tailIntCoords k) ∈ rectBand B b :=
    mem_rectBand_bandOfTail hB_pos _
  rw [hk_eq, latticePoint_joinIntCoords, mul_comm (T 0),
    moduloResidualMD_toEuclideanLin_joinCoords_of_nonpos hV hΩ hB_pos hf hvar hx₁ hmem,
    show -((k 0 : ℝ) * T 0) = ((-k 0 : ℤ) : ℝ) * T 0 by push_cast; ring,
    partialResidualMD_eq_sum_ceil hT₀, bandInitConst_reflectFirst hV, joinIntCoords_apply_zero]

/-- Discrete Heaviside forward-difference identity `⟪1_{[m+N,∞)}, Δ^N[· - m]⟫ = 1`
(`Proofs/InputRecClean.tex:48-54`). -/
theorem discrete_heaviside_fwdDiff_shift (N : ℕ) (m : ℤ) :
    seqInner (fun k₁ : ℤ ↦ if m + (N : ℤ) ≤ k₁ then (1 : ℝ) else 0)
      (fun k₁ : ℤ ↦ fwdDiffKernel N (k₁ - m)) = 1 := by
  rw [seqInner_eq_sum_of_support_subset _ _ ((Finset.range (N + 1)).image fun j : ℕ ↦ m + (j : ℤ))
    fun k hk ↦ ?_, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  · convert sum_fwdDiffKernel_step_left N (m + (N : ℤ)) using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_sub_cancel_left, add_sub_cancel_right, mul_comm]
  · by_cases h0 : k - m < 0
    · exact fwdDiffKernel_eq_zero_of_lt_zero h0
    · exact fwdDiffKernel_eq_zero_of_gt (lt_of_not_ge fun hle ↦ hk (Finset.mem_image.mpr
        ⟨(k - m).toNat, Finset.mem_range.mpr (by omega), by omega⟩))

end DiscreteResidual

/-! ### 2. Constructive Band-Offset and Fold-Window Reconstruction -/

section ConstructiveAlgorithms

/-- Prefix band agreeing with `b` on indices `< t`, taking `c` at `t`, and `0` on indices `> t`. -/
def prefixBand {D : ℕ} (b : Fin (D - 1) → ℤ) (t : Fin (D - 1)) (c : ℤ) : Fin (D - 1) → ℤ :=
  fun i ↦ if i.1 < t.1 then b i else if i = t then c else 0

theorem prefixBand_def {D : ℕ} (b : Fin (D - 1) → ℤ) (t : Fin (D - 1)) (c : ℤ) :
    prefixBand b t c = fun i ↦ if i.1 < t.1 then b i else if i = t then c else 0 := by rfl

@[simp] theorem prefixBand_apply_self {D : ℕ} (b : Fin (D - 1) → ℤ) (t : Fin (D - 1)) (c : ℤ) :
    prefixBand b t c t = c := by simp [prefixBand]

/-- Signed inter-band step sum along axis `t` from `0` to `b t` along the canonical prefix path. -/
def axisInitConstDiff {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) (t : Fin (D - 1)) : ℤ :=
  if 0 ≤ b t then
    ∑ s ∈ Finset.range (b t).toNat,
      bandInitStep h N (seqInner y
        (bandFilter B T N (prefixBand b t (s : ℤ)) (prefixBand b t ((s : ℤ) + 1)) t))
  else
    -∑ s ∈ Finset.range (-b t).toNat,
      bandInitStep h N (seqInner y
        (bandFilter B T N (prefixBand b t (-(s : ℤ) - 1)) (prefixBand b t (-(s : ℤ))) t))

/-- Constructive recovery of `M_b - M_0` by walking coordinate-by-coordinate from `0` to `b`
(`Proofs/InputRecClean.tex:1`). -/
def reconstructRelInitConst {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) : ℤ :=
  ∑ t : Fin (D - 1), axisInitConstDiff B h N T y b t

theorem reconstructRelInitConst_def {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) :
    reconstructRelInitConst B h N T y b =
      ∑ t : Fin (D - 1), axisInitConstDiff B h N T y b t := by rfl

/-- Recursively scans `[cur, cur + fuel)` for fold-window starts where `h/2 ≤ |⟪y, ψ_{b,m}⟫|`,
advancing by `N + 1` after each detection (`Proofs/InputRecClean.tex:18-27`). -/
def detectFoldStartsFrom {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | cur, fuel + 1 =>
    if h / 2 ≤ |seqInner y (foldFilter B T N b (cur : ℤ))| then
      (cur : ℤ) :: detectFoldStartsFrom B h N T y b (cur + N + 1) (fuel - N)
    else
      detectFoldStartsFrom B h N T y b (cur + 1) fuel

/-- Reconstructed positive-axis fold step sum at index `k₁ ≥ 0` from detected fold starts and signs
(`Proofs/InputRecClean.tex:18-54`). -/
def reconstructPosFoldSum {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) (k₁ : ℤ) : ℝ :=
  ((detectFoldStartsFrom B h N T y b 1 k₁.toNat).map fun m ↦
    if m + (N : ℤ) ≤ k₁ then (-intSign (seqInner y (foldFilter B T N b m)) : ℝ) else 0).sum

/-- First-coordinate reflection of a discrete lattice sequence: `y⁻[k₁, k̄] = y[-k₁, k̄]`. -/
def reflectFirstSeq {D : ℕ} [NeZero D] (y : (Fin D → ℤ) → ℝ) : (Fin D → ℤ) → ℝ :=
  fun k ↦ y (joinIntCoords (-headIntCoord k) (tailIntCoords k))

theorem reflectFirstSeq_def {D : ℕ} [NeZero D] (y : (Fin D → ℤ) → ℝ) :
    reflectFirstSeq y = fun k ↦ y (joinIntCoords (-headIntCoord k) (tailIntCoords k)) := by rfl

/-- Constructive relative residual `ε̃[k] = ε[k] - h M_0` recovered from `(B, h, N, T, y)`. -/
def reconstructRelResidual {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (k : Fin D → ℤ) : ℝ :=
  let b := bandOfTail B (tailScaledVec T (tailIntCoords k))
  let mRel := reconstructRelInitConst B h N T y b
  let foldSum :=
    if 0 ≤ k 0 then reconstructPosFoldSum B h N T y b (k 0)
    else reconstructPosFoldSum B h N T (reflectFirstSeq y) b (-k 0)
  h * ((mRel : ℝ) + foldSum)

/-- Constructive input sample reconstruction `γ̃[k] = y[k] + ε̃[k]` (`\label{eq:input_rec}`). -/
def reconstructSamples {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (k : Fin D → ℤ) : ℝ :=
  y k + reconstructRelResidual B h N T y k

theorem reconstructSamples_def {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (y : (Fin D → ℤ) → ℝ) (k : Fin D → ℤ) :
    reconstructSamples B h N T y k = y k + reconstructRelResidual B h N T y k := by rfl

private theorem prefixBand_step_eq_ne {D : ℕ} (b : Fin (D - 1) → ℤ) (t : Fin (D - 1))
    (c₁ c₂ : ℤ) {j : Fin (D - 1)} (hj : j ≠ t) :
    prefixBand b t c₁ j = prefixBand b t c₂ j := by
  simp [prefixBand, hj]

/-- Exact recovery of `M_b - M_0` along the canonical prefix path under edgewise bounded noise. -/
theorem reconstructRelInitConst_eq {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ}
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) (hcond4 : ∀ j : Fin (D - 1), ((N : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hcond1 : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    {η : (Fin D → ℤ) → ℝ} (b : Fin (D - 1) → ℤ)
    (hnoise_pos : ∀ (t : Fin (D - 1)), 0 ≤ b t → ∀ s : ℕ, s < (b t).toNat →
      |seqInner η (bandFilter B T N (prefixBand b t (s : ℤ))
        (prefixBand b t ((s : ℤ) + 1)) t)| <
        h / 2 - (T ⟨t.1 + 1, by omega⟩ * Ω ⟨t.1 + 1, by omega⟩ * Real.exp 1) ^ N * supNorm f)
    (hnoise_neg : ∀ (t : Fin (D - 1)), b t < 0 → ∀ s : ℕ, s < (-b t).toNat →
      |seqInner η (bandFilter B T N (prefixBand b t (-(s : ℤ) - 1))
        (prefixBand b t (-(s : ℤ))) t)| <
        h / 2 - (T ⟨t.1 + 1, by omega⟩ * Ω ⟨t.1 + 1, by omega⟩ * Real.exp 1) ^ N * supNorm f) :
    reconstructRelInitConst B h N T
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k) b =
      bandInitConst V B lam h f b - bandInitConst V B lam h f 0 := by
  let y : (Fin D → ℤ) → ℝ := fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k
  let M : (Fin (D - 1) → ℤ) → ℤ := bandInitConst V B lam h f
  let pref : ℕ → (Fin (D - 1) → ℤ) := fun r i ↦ if i.1 < r then b i else 0
  have haxis : ∀ t : Fin (D - 1),
      axisInitConstDiff B h N T y b t = M (pref (t.1 + 1)) - M (pref t.1) := fun t ↦ by
    have hNB_le : N + 1 ≤ N_B t := nat_succ_le_of_mul_lt_of_eq_mul (hT t) (hB t) (hcond4 t)
    have hpre0 : prefixBand b t 0 = pref t.1 := by
      ext i; by_cases hi : i.1 < t.1
      · simp [prefixBand, pref, hi]
      · by_cases hit : i = t <;> simp [prefixBand, pref, hi, hit]
    have hpre1 : prefixBand b t (b t) = pref (t.1 + 1) := by
      ext i; by_cases hi : i.1 < t.1
      · simp [prefixBand, pref, hi, Nat.lt_succ_of_lt hi]
      · by_cases hit : i = t
        · subst hit; simp [prefixBand, pref]
        · have hgt : ¬ i.1 < t.1 + 1 := by
            have hne : i.1 ≠ t.1 := fun h ↦ hit (Fin.ext h)
            omega
          simp [prefixBand, pref, hi, hit, hgt]
    dsimp only [axisInitConstDiff]
    split_ifs with hbt
    · have hterm : ∀ s ∈ Finset.range (b t).toNat,
          bandInitStep h N (seqInner y
            (bandFilter B T N (prefixBand b t (s : ℤ)) (prefixBand b t ((s : ℤ) + 1)) t)) =
          M (prefixBand b t ((s + 1 : ℕ) : ℤ)) - M (prefixBand b t (s : ℤ)) := fun s hs ↦ by
        have hstep := bandInitConst_eq_add_bandInitStep hV hΩ hB_pos
          (b := prefixBand b t (s : ℤ)) (bstar := prefixBand b t ((s : ℤ) + 1)) (jstar := t)
          (by simp) (fun j hj ↦ prefixBand_step_eq_ne b t _ _ hj) hT hN_B hB hNB_le hN hf hcond1
          (hnoise_pos t hbt s (Finset.mem_range.mp hs))
        push_cast; dsimp only [M, y]; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun s ↦ M (prefixBand b t (s : ℤ))),
        Nat.cast_zero, Int.toNat_of_nonneg hbt, hpre0, hpre1]
    · have hlt : b t < 0 := not_le.mp hbt
      have hterm : ∀ s ∈ Finset.range (-b t).toNat,
          bandInitStep h N (seqInner y
            (bandFilter B T N (prefixBand b t (-(s : ℤ) - 1)) (prefixBand b t (-(s : ℤ))) t)) =
          M (prefixBand b t (-(s : ℤ))) - M (prefixBand b t (-((s + 1 : ℕ) : ℤ))) := fun s hs ↦ by
        have hstep := bandInitConst_eq_add_bandInitStep hV hΩ hB_pos
          (b := prefixBand b t (-(s : ℤ) - 1)) (bstar := prefixBand b t (-(s : ℤ))) (jstar := t)
          (by simp) (fun j hj ↦ prefixBand_step_eq_ne b t _ _ hj) hT hN_B hB hNB_le hN hf hcond1
          (hnoise_neg t hlt s (Finset.mem_range.mp hs))
        have harg : -((s + 1 : ℕ) : ℤ) = -(s : ℤ) - 1 := by push_cast; ring
        rw [harg]; dsimp only [M, y]; linarith
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_range_sub' (fun s ↦ M (prefixBand b t (-(s : ℤ)))),
        Nat.cast_zero, neg_zero, Int.toNat_of_nonneg (by omega : 0 ≤ -b t), neg_neg, hpre0, hpre1]
      ring
  rw [reconstructRelInitConst_def, Finset.sum_congr rfl fun t _ ↦ haxis t]
  have hfin : ∑ t : Fin (D - 1), (M (pref (t.1 + 1)) - M (pref t.1)) =
      ∑ r ∈ Finset.range (D - 1), (M (pref (r + 1)) - M (pref r)) :=
    (Fin.sum_univ_eq_sum_range (fun r ↦ M (pref (r + 1)) - M (pref r)) (D - 1))
  rw [hfin, Finset.sum_range_sub (fun r ↦ M (pref r))]
  have hp0 : pref 0 = 0 := by ext i; simp [pref]
  have hpD : pref (D - 1) = b := by ext i; simp [pref, i.isLt]
  rw [hp0, hpD]

private theorem sum_detectFoldStartsFrom_eq {D : ℕ} [NeZero D] (B h : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (T : Fin D → ℝ) (y : (Fin D → ℤ) → ℝ) (b : Fin (D - 1) → ℤ) {R : ℕ} (a : ℕ → ℕ)
    (hsep_a : ∀ r, 1 ≤ r → r < R → a r + N + 1 ≤ a (r + 1)) (g : ℤ → ℝ) (cur fuel : ℕ)
    (hinv : ∀ r ∈ Finset.Icc 1 R, cur ≤ a r ∨ a r + N ≤ cur)
    (hdet : ∀ m : ℕ, cur ≤ m → m < cur + fuel →
      (h / 2 ≤ |seqInner y (foldFilter B T N b (m : ℤ))| ↔
        ∃ r ∈ Finset.Icc 1 R, a r ≤ m ∧ m ≤ a r + N - 1)) :
    ((detectFoldStartsFrom B h N T y b cur fuel).map g).sum =
      ∑ r ∈ (Finset.Icc 1 R).filter (fun r ↦ cur ≤ a r ∧ a r < cur + fuel), g (a r : ℤ) := by
  have hmono_a : ∀ i j, 1 ≤ i → i < j → j ≤ R → a i + N + 1 ≤ a j := fun i j hi hij hj ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · have h1 := ih hlt (by omega)
        have h2 := hsep_a j (by omega) (by omega)
        omega
      · exact hsep_a i hi (by omega)
  induction fuel using Nat.strong_induction_on generalizing cur with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      simp only [detectFoldStartsFrom, List.map_nil, List.sum_nil, add_zero]
      exact (Finset.sum_eq_zero fun r hr ↦ by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hr; omega).symm
    | succ f =>
      simp only [detectFoldStartsFrom]
      split_ifs with hcur
      · obtain ⟨r₀, hr₀, hlo, hhi⟩ := (hdet cur le_rfl (by omega)).mp hcur
        obtain ⟨hr₀1, hr₀R⟩ := Finset.mem_Icc.mp hr₀
        have ha_r₀ : a r₀ = cur := by
          rcases hinv r₀ hr₀ with hle | hge <;> omega
        have hinv' : ∀ r ∈ Finset.Icc 1 R, cur + N + 1 ≤ a r ∨ a r + N ≤ cur + N + 1 :=
          fun r hr ↦ by
            obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
            rcases lt_trichotomy r r₀ with hlt | rfl | hgt
            · right; have := hmono_a r r₀ hr1 hlt hr₀R; omega
            · right; omega
            · left; have := hmono_a r₀ r hr₀1 hgt hrR; omega
        have hdet' : ∀ m : ℕ, cur + N + 1 ≤ m → m < cur + N + 1 + (f - N) →
            (h / 2 ≤ |seqInner y (foldFilter B T N b (m : ℤ))| ↔
              ∃ r ∈ Finset.Icc 1 R, a r ≤ m ∧ m ≤ a r + N - 1) :=
          fun m hm1 hm2 ↦ hdet m (by omega) (by omega)
        have hrec := ih (f - N) (by omega) (cur + N + 1) hinv' hdet'
        rw [List.map_cons, List.sum_cons, hrec]
        have hnot : r₀ ∉ (Finset.Icc 1 R).filter
            (fun r ↦ cur + N + 1 ≤ a r ∧ a r < cur + N + 1 + (f - N)) := fun hm ↦ by
          have := (Finset.mem_filter.mp hm).2.1; omega
        have hset : (Finset.Icc 1 R).filter (fun r ↦ cur ≤ a r ∧ a r < cur + (f + 1)) =
            insert r₀ ((Finset.Icc 1 R).filter
              (fun r ↦ cur + N + 1 ≤ a r ∧ a r < cur + N + 1 + (f - N))) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hr, h1, h2⟩
            obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
            rcases lt_trichotomy r r₀ with hlt | rfl | hgt
            · have := hmono_a r r₀ hr1 hlt hr₀R; omega
            · exact Or.inl rfl
            · right; have := hmono_a r₀ r hr₀1 hgt hrR; exact ⟨hr, by omega, by omega⟩
          · rintro (rfl | ⟨hr, h1, h2⟩)
            · exact ⟨hr₀, by omega, by omega⟩
            · exact ⟨hr, by omega, by omega⟩
        rw [hset, Finset.sum_insert hnot, ha_r₀]
      · have hinv' : ∀ r ∈ Finset.Icc 1 R, cur + 1 ≤ a r ∨ a r + N ≤ cur + 1 := fun r hr ↦ by
          rcases hinv r hr with hle | hge
          · left
            by_contra hlt
            have heq : a r = cur := by omega
            exact hcur ((hdet cur le_rfl (by omega)).mpr ⟨r, hr, by omega, by omega⟩)
          · right; omega
        have hdet' : ∀ m : ℕ, cur + 1 ≤ m → m < cur + 1 + f →
            (h / 2 ≤ |seqInner y (foldFilter B T N b (m : ℤ))| ↔
              ∃ r ∈ Finset.Icc 1 R, a r ≤ m ∧ m ≤ a r + N - 1) :=
          fun m hm1 hm2 ↦ hdet m (by omega) (by omega)
        rw [ih f (by omega) (cur + 1) hinv' hdet']
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter]
        refine and_congr_right fun hr ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨?_, by omega⟩⟩
        rcases hinv' r hr with hge | hle
        · exact hge
        · have heq : a r = cur := by omega
          exact absurd ((hdet cur le_rfl (by omega)).mpr ⟨r, hr, by omega, by omega⟩) hcur

/-- Exact positive-axis fold-sum recovery on `0 ≤ k₁` under filtered noise bounds on
`m ∈ [1, k₁]` (`Proofs/InputRecClean.tex:18-54`). -/
theorem reconstructPosFoldSum_eq {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (hsep : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    {η : (Fin D → ℤ) → ℝ} (b : Fin (D - 1) → ℤ) {k₁ : ℤ} (hk₁ : 0 ≤ k₁)
    (hnoise : ∀ m ∈ Finset.Icc (1 : ℤ) k₁,
      |seqInner η (foldFilter B T N b m)| < h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f) :
    reconstructPosFoldSum B h N T
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k) b k₁ =
      ∑ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h f b),
        if ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ k₁
        then (foldSignMD V B lam h f b r : ℝ) else 0 := by
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := hvar.trans_le (min_le_left _ _); linarith
  set R : ℕ := maxFoldCountPos V B lam h f b
  let c : ℕ → ℤ := fun r ↦ ⌈foldTimeMD V B lam h f b r / T 0⌉
  let a : ℕ → ℕ := fun r ↦ (c r - (N : ℤ)).toNat
  have hc0 : c 0 = 0 := by simp [c, foldTimeMD_zero]
  have hc_step : ∀ r, r < R → c r + (N : ℤ) + 1 ≤ c (r + 1) :=
    fun r hr ↦ ceil_foldTimeMD_add_lt_succ hV hΩ hB_pos hT₀ hf hvar b hr hsep
  have hc_pos : ∀ r, 1 ≤ r → r ≤ R → (N : ℤ) + 1 ≤ c r := fun r hr1 hrR ↦ by
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · have := hc_step 0 (by omega); omega
      · have := ih hrp (by omega); have := hc_step r (by omega); omega
  have ha_cast : ∀ r, 1 ≤ r → r ≤ R → (a r : ℤ) = c r - (N : ℤ) := fun r hr1 hrR ↦ by
    have := hc_pos r hr1 hrR; dsimp only [a]; omega
  have ha_ge1 : ∀ r, 1 ≤ r → r ≤ R → 1 ≤ a r := fun r hr1 hrR ↦ by
    have := hc_pos r hr1 hrR; have := ha_cast r hr1 hrR; omega
  have hsep_a : ∀ r, 1 ≤ r → r < R → a r + N + 1 ≤ a (r + 1) := fun r hr1 hrR ↦ by
    have h1 := ha_cast r hr1 hrR.le
    have h2 := ha_cast (r + 1) (by omega) hrR
    have h3 := hc_step r hrR; omega
  let y : (Fin D → ℤ) → ℝ := fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k
  let g : ℤ → ℝ :=
    fun m ↦ if m + (N : ℤ) ≤ k₁ then (-intSign (seqInner y (foldFilter B T N b m)) : ℝ) else 0
  have hsum := sum_detectFoldStartsFrom_eq B h hN T y b a hsep_a g 1 k₁.toNat
    (fun r hr ↦ Or.inl (ha_ge1 r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2))
    (fun m hm1 hm2 ↦ by
      have hm_mem : (m : ℤ) ∈ Finset.Icc (1 : ℤ) k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [abs_seqInner_noisy_foldFilter_ge_iff hV (hΩ 0) hB_pos hh.le hT₀.le hT hN_B hB hf N b
        (m : ℤ) (hnoise (m : ℤ) hm_mem),
        mem_foldSupport_iff_of_nonneg_of_sep hV hΩ hB_pos hT₀ hT hN_B hB hN hf hvar b hsep
          (by omega : (0 : ℤ) ≤ (m : ℤ))]
      refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
      obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
      have ha := ha_cast r hr1 hrR; change c r - (N : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ c r - 1 ↔ _
      omega)
  change ((detectFoldStartsFrom B h N T y b 1 k₁.toNat).map g).sum = _
  rw [hsum, Finset.sum_filter]
  have hto : (k₁.toNat : ℤ) = k₁ := Int.toNat_of_nonneg hk₁
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
  have ha := ha_cast r hr1 hrR
  have hge1 := ha_ge1 r hr1 hrR
  by_cases hck : c r ≤ k₁
  · have hcond1 : 1 ≤ a r ∧ a r < 1 + k₁.toNat := ⟨hge1, by omega⟩
    have hck' : ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ k₁ := hck
    have hm_mem : c r - (N : ℤ) ∈ Finset.Icc (1 : ℤ) k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsign := intSign_seqInner_noisy_foldFilter_at_foldStart hV hΩ hB_pos hT₀ hT hN_B hB hN
      hf hvar b hsep hr1 hrR (hnoise (c r - (N : ℤ)) hm_mem)
    simp only [hcond1, hck', ↓reduceIte]
    dsimp only [g]
    rw [ha, sub_add_cancel]
    simp only [hck, ↓reduceIte, y, c]
    exact_mod_cast hsign
  · have hck' : ¬ ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ k₁ := hck
    by_cases hcond1 : 1 ≤ a r ∧ a r < 1 + k₁.toNat
    · have hack : ¬ (a r : ℤ) + (N : ℤ) ≤ k₁ := by omega
      simp only [hcond1, hck', and_self, ↓reduceIte, g, hack]
    · simp only [hcond1, hck', ↓reduceIte]

end ConstructiveAlgorithms

/-! ### 3. Theorem 2 (`\label{th:input_rec}`) and Continuous Nyquist Corollary -/

section NoiselessReconstruction

/-- Helper converting the division form `(N + 1) * T₀ < h / (Ω₀ * ‖f‖_∞)` (`1script.tex:595`)
into the product form `((N : ℝ) + 1) * T₀ * (Ω₀ * ‖f‖_∞) < h`. -/
theorem mul_lt_of_lt_div_pos {N : ℕ} {T₀ h Ω₀ normF : ℝ} (hpos : 0 < Ω₀ * normF)
    (hlt : ((N : ℝ) + 1) * T₀ < h / (Ω₀ * normF)) :
    ((N : ℝ) + 1) * T₀ * (Ω₀ * normF) < h :=
  (lt_div_iff₀ hpos).mp hlt

private theorem seqInner_reflectFirstSeq_foldFilter_eq {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB_pos : 0 < B) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (N : ℕ)
    (b : Fin (D - 1) → ℤ) {m : ℤ} (hm : 0 ≤ m) :
    seqInner (reflectFirstSeq (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k)))
      (foldFilter B T N b m) =
      seqInner (fun k ↦ moduloHysteresisMD V B lam h (reflectFirst V f) (latticePoint V T k))
        (foldFilter B T N b m) := by
  simp only [seqInner_eq_sum_of_support_subset _ (foldFilter B T N b m)
    (foldFilterSupport N_B N b m)
    (fun k hk ↦ foldFilter_eq_zero_of_notMem_support hT hB N b m hk)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk₀ : 0 ≤ headIntCoord k := by
    have := (Finset.mem_Icc.mp (mem_foldFilterSupport_iff.mp hk).1).1; omega
  have hx₁ : 0 ≤ T 0 * (headIntCoord k : ℝ) := mul_nonneg hT₀.le (by exact_mod_cast hk₀)
  have hval : reflectFirstSeq (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)) k =
      moduloHysteresisMD V B lam h (reflectFirst V f) (latticePoint V T k) := by
    rw [reflectFirstSeq_def]; dsimp only
    rw [latticePoint_joinIntCoords, Int.cast_neg, mul_neg,
      moduloHysteresisMD_reflectFirst_of_nonneg hV hΩ hB_pos hf hvar hx₁,
      ← latticePoint_joinIntCoords, joinIntCoords_headIntCoord_tailIntCoords]
  rw [hval]

private theorem detectFoldStartsFrom_congr {D : ℕ} [NeZero D] (B h : ℝ) (N : ℕ) (T : Fin D → ℝ)
    {y₁ y₂ : (Fin D → ℤ) → ℝ} (b : Fin (D - 1) → ℤ) (cur fuel : ℕ)
    (heq : ∀ m : ℕ, cur ≤ m → m < cur + fuel →
      seqInner y₁ (foldFilter B T N b (m : ℤ)) = seqInner y₂ (foldFilter B T N b (m : ℤ))) :
    detectFoldStartsFrom B h N T y₁ b cur fuel = detectFoldStartsFrom B h N T y₂ b cur fuel := by
  induction fuel using Nat.strong_induction_on generalizing cur with
  | ind fuel ih =>
    cases fuel with
    | zero => simp only [detectFoldStartsFrom]
    | succ f =>
      simp only [detectFoldStartsFrom, heq cur le_rfl (by omega)]
      split_ifs
      · congr 1; exact ih (f - N) (by omega) (cur + N + 1) fun m h1 h2 ↦ heq m (by omega) (by omega)
      · exact ih f (by omega) (cur + 1) fun m h1 h2 ↦ heq m (by omega) (by omega)

/-- **Theorem 2 (`\label{th:input_rec}`, `1script.tex:589-600`, `Proofs/InputRecClean.tex`)**:
noiseless exact recovery of `f(V T k) - h M_0` across the entire lattice `ℤ^D`. -/
theorem th_input_rec {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hcond1 : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hcond2 : ∀ d : Fin D, (T d * Ω d * Real.exp 1) ^ N * supNorm f < h / 2)
    (hcond3 : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    (hcond4 : ∀ j : Fin (D - 1), ((N : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B) :
    ∀ k : Fin D → ℤ,
      reconstructSamples B h N T
        (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)) k =
        f (latticePoint V T k) - h * (bandInitConst V B lam h f 0 : ℝ) := by
  have hvar := intraBandVar_lt_of_mul_lt hV hΩ hB_pos hf hcond1
  have hz_inner : ∀ ψ : (Fin D → ℤ) → ℝ, seqInner (0 : (Fin D → ℤ) → ℝ) ψ = 0 := fun ψ ↦ by
    simp [seqInner_def]
  intro k
  set b : Fin (D - 1) → ℤ := bandOfTail B (tailScaledVec T (tailIntCoords k))
  have hm_rel : reconstructRelInitConst B h N T
      (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)) b =
      bandInitConst V B lam h f b - bandInitConst V B lam h f 0 := by
    simpa only [Pi.zero_apply, add_zero] using reconstructRelInitConst_eq hV hΩ hB_pos hT hN_B hB hN
      hcond4 hf hcond1 (η := 0) b
      (fun t _ _ _ ↦ by rw [hz_inner, abs_zero]; linarith [hcond2 ⟨t.1 + 1, by omega⟩])
      (fun t _ _ _ ↦ by rw [hz_inner, abs_zero]; linarith [hcond2 ⟨t.1 + 1, by omega⟩])
  have hres_eq : reconstructRelResidual B h N T
      (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)) k =
      moduloResidualMD V B lam h f (latticePoint V T k) -
        h * (bandInitConst V B lam h f 0 : ℝ) := by
    dsimp only [reconstructRelResidual]
    change h * ((reconstructRelInitConst B h N T _ b : ℝ) + _) = _
    rw [hm_rel]
    split_ifs with hk₀
    · have hpos := reconstructPosFoldSum_eq hV hΩ hB_pos hT₀ hT hN_B hB hN hf hvar hcond3 (η := 0)
        b hk₀ fun m _ ↦ by rw [hz_inner, abs_zero]; linarith [hcond2 0]
      simp only [Pi.zero_apply, add_zero] at hpos
      rw [hpos, moduloResidualMD_latticePoint_eq_sum_ceil_of_nonneg hV hB_pos hT₀ f hk₀]
      push_cast; ring
    · have hk_le : k 0 ≤ 0 := le_of_not_ge hk₀
      obtain ⟨hf_r, hsup_r⟩ := isLatticePaleyWiener_reflectFirst hV hf
      have hvar_r : intraBandVar V B (reflectFirst V f) < min (h / 2) (2 * lam - 3 * h) := by
        rwa [intraBandVar_reflectFirst hV]
      have hsep_r : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm (reflectFirst V f)) < h := by
        rwa [hsup_r]
      have hcongr : ∀ m : ℕ, 1 ≤ m → m < 1 + (-k 0).toNat →
          seqInner (reflectFirstSeq (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)))
            (foldFilter B T N b (m : ℤ)) =
          seqInner (fun j ↦ moduloHysteresisMD V B lam h (reflectFirst V f) (latticePoint V T j))
            (foldFilter B T N b (m : ℤ)) :=
        fun m _ _ ↦ seqInner_reflectFirstSeq_foldFilter_eq hV hΩ hB_pos hT₀ hT hB hf hvar N b
          (Int.natCast_nonneg m)
      have hlist := detectFoldStartsFrom_congr B h N T b 1 (-k 0).toNat hcongr
      have hsum_refl : reconstructPosFoldSum B h N T
          (reflectFirstSeq (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j))) b (-k 0) =
          reconstructPosFoldSum B h N T
            (fun j ↦ moduloHysteresisMD V B lam h (reflectFirst V f) (latticePoint V T j)) b
            (-k 0) := by
        dsimp only [reconstructPosFoldSum]
        rw [hlist]; congr 1
        refine List.map_congr_left fun m hm ↦ ?_
        have hmem_range : ∀ cur fuel (x : ℤ),
            x ∈ detectFoldStartsFrom B h N T
              (fun j ↦ moduloHysteresisMD V B lam h (reflectFirst V f) (latticePoint V T j))
              b cur fuel → (cur : ℤ) ≤ x ∧ x < (cur + fuel : ℤ) := by
          intro cur fuel; induction fuel using Nat.strong_induction_on generalizing cur with
          | ind fuel ih =>
            intro x hx; cases fuel with
            | zero => simp [detectFoldStartsFrom] at hx
            | succ f' =>
              simp only [detectFoldStartsFrom] at hx
              split_ifs at hx
              · rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · have := ih (f' - N) (by omega) (cur + N + 1) x hx'; omega
              · have := ih f' (by omega) (cur + 1) x hx; omega
        have ⟨hm1, hm2⟩ := hmem_range 1 (-k 0).toNat m hm
        have hm_eq := hcongr m.toNat (by omega) (by omega)
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ m)] at hm_eq
        rw [hm_eq]
      have hneg := reconstructPosFoldSum_eq hV hΩ hB_pos hT₀ hT hN_B hB hN hf_r hvar_r hsep_r
        (η := 0) b (by omega : 0 ≤ -k 0)
        fun m _ ↦ by rw [hz_inner, abs_zero, hsup_r]; linarith [hcond2 0]
      simp only [Pi.zero_apply, add_zero] at hneg
      rw [hsum_refl, hneg,
        moduloResidualMD_latticePoint_eq_sum_ceil_of_nonpos hV hΩ hB_pos hT₀ hf hvar hk_le]
      push_cast; ring
  rw [reconstructSamples_def, hres_eq, moduloResidualMD_def]; ring

/-- Continuous-time Nyquist corollary of Theorem 2 (`\label{th:input_rec}`): when `0 < Ω d` and
`T d ≤ π / Ω d` for all `d`, `reconstructSamples` uniquely determines `f` and the offset `h M_0`
among `IsLatticePaleyWiener V Ω` signals. -/
theorem th_input_rec_continuous {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ_pos : ∀ d, 0 < Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hNyq : ∀ d : Fin D, T d ≤ Real.pi / Ω d)
    {N : ℕ} (hN : 1 ≤ N) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hg : IsLatticePaleyWiener V Ω g)
    (hcond1 : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hcond2 : ∀ d : Fin D, (T d * Ω d * Real.exp 1) ^ N * supNorm f < h / 2)
    (hcond3 : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    (hcond4 : ∀ j : Fin (D - 1), ((N : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B)
    {c : ℝ}
    (hmatch : ∀ k : Fin D → ℤ,
      g (latticePoint V T k) =
        reconstructSamples B h N T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j)) k + c) :
    c = h * (bandInitConst V B lam h f 0 : ℝ) ∧ g = f := by
  have hΩ : ∀ d, 0 ≤ Ω d := fun d ↦ (hΩ_pos d).le
  have hT_all : ∀ d : Fin D, 0 < T d := fun ⟨i, hi⟩ ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact hT₀
    · have hfin : (⟨i, hi⟩ : Fin D) = ⟨(⟨i - 1, by omega⟩ : Fin (D - 1)).1 + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin]; exact hT ⟨i - 1, by omega⟩
  have hrec := th_input_rec hV hΩ hB_pos hT₀ hT hN_B hB hN hf hcond1 hcond2 hcond3 hcond4
  have hdiff_const : ∀ k : Fin D → ℤ,
      (g - f) (latticePoint V T k) = c - h * (bandInitConst V B lam h f 0 : ℝ) := fun k ↦ by
    simp only [Pi.sub_apply, hmatch k, hrec k]; ring
  have hfg : IsLatticePaleyWiener V Ω (g - f) := hg.sub hf
  let seq : ℕ → EuclideanSpace ℝ (Fin D) := fun n ↦ latticePoint V T (joinIntCoords (n : ℤ) 0)
  have hnorm_atTop : Tendsto (fun n : ℕ ↦ ‖seq n‖) atTop atTop := by
    let e₀ : EuclideanSpace ℝ (Fin D) := joinCoords (T 0) 0
    have he₀ : V.toEuclideanLin e₀ ≠ 0 := fun hz ↦ by
      have h0 : e₀ = 0 := by simpa [hz] using (inv_toEuclideanLin_apply hV e₀).symm
      have h00 : e₀ 0 = 0 := by rw [h0]; rfl
      have he00 : e₀ 0 = T 0 := joinCoords_apply_zero (T 0) 0
      linarith
    have hseq_eq : ∀ n : ℕ, seq n = (n : ℝ) • V.toEuclideanLin e₀ := fun n ↦ by
      dsimp only [seq]; rw [← map_smul, latticePoint_joinIntCoords]; congr 1; ext ⟨i, hi⟩
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp [e₀, mul_comm]
      · obtain ⟨j, hj⟩ : ∃ j : Fin (D - 1), (⟨i, hi⟩ : Fin D) = ⟨j.1 + 1, by omega⟩ :=
          ⟨⟨i - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [hj]; simp [e₀]
    simp_rw [hseq_eq, norm_smul, Real.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr he₀)
  have hlim0 : Tendsto (fun n : ℕ ↦ (g - f) (seq n)) atTop (nhds 0) := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨K, hKc, hKs⟩ := Filter.mem_cocompact.mp (hfg.tendsto_cocompact hs)
    obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall 0
    filter_upwards [hnorm_atTop (Filter.Ioi_mem_atTop R)] with n hn
    apply hKs
    intro hmem
    have hle := mem_closedBall_zero_iff.mp (hKR hmem)
    exact absurd (lt_of_lt_of_le hn hle) (lt_irrefl _)
  have hlimc : Tendsto (fun n : ℕ ↦ (g - f) (seq n)) atTop
      (nhds (c - h * (bandInitConst V B lam h f 0 : ℝ))) :=
    tendsto_const_nhds.congr fun n ↦ (hdiff_const (joinIntCoords (n : ℤ) 0)).symm
  have hc0 : c - h * (bandInitConst V B lam h f 0 : ℝ) = 0 := tendsto_nhds_unique hlimc hlim0
  have hc_eq : c = h * (bandInitConst V B lam h f 0 : ℝ) := sub_eq_zero.mp hc0
  refine ⟨hc_eq, eq_of_isLatticePaleyWiener_of_latticeSamples_eq hV hΩ_pos hT_all hNyq hg hf
    fun k ↦ by rw [hmatch k, hrec k, hc_eq]; ring⟩

end NoiselessReconstruction

/-! ### 4. Theorem 3 (`\label{th:noisy_input_rec}`) and Asymptotic Recovery -/

section NoisyReconstruction

/-- Zero-based finite band box `∏_{j} [0, B_max j)` (`\label{th:noisy_input_rec}`). -/
def bandBox {D : ℕ} (B_max : Fin (D - 1) → ℕ) : Finset (Fin (D - 1) → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Ico (0 : ℤ) (B_max j : ℤ)

@[simp] theorem mem_bandBox_iff {D : ℕ} {B_max : Fin (D - 1) → ℕ} {b : Fin (D - 1) → ℤ} :
    b ∈ bandBox B_max ↔ ∀ j : Fin (D - 1), 0 ≤ b j ∧ b j < (B_max j : ℤ) := by
  simp [bandBox, Fintype.mem_piFinset]

/-- Zero-based finite sample grid `[0, K₁) × ∏ [0, B_max j * N_B j)` aligned with `bandBox B_max`
(repairing the off-by-one 1-based indexing in `1script.tex:616`). -/
def sampleBox {D : ℕ} (K₁ : ℕ) (B_max N_B : Fin (D - 1) → ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun d ↦
    if h : d.1 = 0 then Finset.Ico (0 : ℤ) (K₁ : ℤ)
    else Finset.Ico (0 : ℤ) ((B_max ⟨d.1 - 1, by have := d.isLt; omega⟩ *
      N_B ⟨d.1 - 1, by have := d.isLt; omega⟩ : ℕ) : ℤ)

@[simp] theorem mem_sampleBox_iff {D : ℕ} [NeZero D] {K₁ : ℕ} {B_max N_B : Fin (D - 1) → ℕ}
    {k : Fin D → ℤ} :
    k ∈ sampleBox K₁ B_max N_B ↔
      (0 ≤ k 0 ∧ k 0 < (K₁ : ℤ)) ∧
        ∀ j : Fin (D - 1), 0 ≤ k ⟨j.1 + 1, by omega⟩ ∧
          k ⟨j.1 + 1, by omega⟩ < ((B_max j * N_B j : ℕ) : ℤ) := by
  rw [sampleBox, Fintype.mem_piFinset]
  constructor
  · intro hk
    refine ⟨by simpa using hk 0, fun j ↦ ?_⟩
    have hj := hk ⟨j.1 + 1, by omega⟩
    simpa [Nat.succ_ne_zero] using hj
  · rintro ⟨h0, htail⟩ ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simpa using h0
    · have hfin : (⟨i, hi⟩ : Fin D) = ⟨(⟨i - 1, by omega⟩ : Fin (D - 1)).1 + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin]
      simpa [Nat.ne_of_gt hp] using htail ⟨i - 1, by omega⟩

/-- Maximum tail sampling period `T_max = max_{d ∈ {2, ..., D}} T_d` (or `1` for `D ≤ 1`). -/
def tailMaxPeriod {D : ℕ} (T : Fin D → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (D - 1))).Nonempty then
    Finset.univ.sup' h fun j : Fin (D - 1) ↦ T ⟨j.1 + 1, by omega⟩
  else 1

/-- Maximum tail sampling-bandwidth product `max_{d ∈ {2, ..., D}} T_d Ω_d` (or `0` for `D ≤ 1`). -/
def tailMaxPeriodBandwidth {D : ℕ} (T Ω : Fin D → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (D - 1))).Nonempty then
    Finset.univ.sup' h fun j : Fin (D - 1) ↦
      T ⟨j.1 + 1, by omega⟩ * Ω ⟨j.1 + 1, by omega⟩
  else 0

/-- Uniform inter-band detection parameter `κ_min` (`\label{th:noisy_input_rec}`,
`1script.tex:622,632`) with the exact central binomial factor `2 * (2 * N).choose N`. -/
def kappaMin {D : ℕ} (h normF σ B : ℝ) (N : ℕ) (T Ω : Fin D → ℝ) : ℝ :=
  (h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ N * normF) /
    (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
    Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2))

theorem kappaMin_def {D : ℕ} (h normF σ B : ℝ) (N : ℕ) (T Ω : Fin D → ℝ) :
    kappaMin h normF σ B N T Ω =
      (h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ N * normF) /
        (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
        Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2)) := by rfl

/-- At `N = 1`, `kappaMin` matches the paper's `√(2^(1+1))` denominator verbatim. -/
theorem kappaMin_one {D : ℕ} (h normF σ B : ℝ) (T Ω : Fin D → ℝ) :
    kappaMin h normF σ B 1 T Ω =
      (h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ 1 * normF) /
        (σ * Real.sqrt ((2 : ℝ) ^ (1 + 1))) *
        Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2)) := by
  rw [kappaMin_def]; norm_num

private def nonzeroAxes {D : ℕ} (v : Fin (D - 1) → ℤ) : Finset (Fin (D - 1)) :=
  Finset.univ.filter fun j ↦ v j ≠ 0

private theorem nonzeroAxes_nonempty {D : ℕ} {v : Fin (D - 1) → ℤ} (hv : v ≠ 0) :
    (nonzeroAxes v).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hv (funext fun j ↦ by
    have hj : j ∉ nonzeroAxes v := by simp [h]
    simpa [nonzeroAxes] using hj)

private def lastNonzeroAxis {D : ℕ} (v : Fin (D - 1) → ℤ) (hv : v ≠ 0) : Fin (D - 1) :=
  (nonzeroAxes v).max' (nonzeroAxes_nonempty hv)

private def treeParent {D : ℕ} (v : Fin (D - 1) → ℤ) (hv : v ≠ 0) : Fin (D - 1) → ℤ :=
  Function.update v (lastNonzeroAxis v hv) (v (lastNonzeroAxis v hv) - 1)

private theorem sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem kappaMin_pos_and_le_bandDetParam {D : ℕ}
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B h σ normF : ℝ} (hB_pos : 0 < B) (hh : 0 < h)
    (hσ : 0 < σ) (hnorm : 0 ≤ normF) {T : Fin D → ℝ}
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) {N : ℕ} (hN : 1 ≤ N)
    (hcond2 : ∀ d : Fin D, (T d * Ω d * Real.exp 1) ^ N * normF < h / 2) :
    0 < kappaMin h normF σ B N T Ω ∧
      ∀ jstar : Fin (D - 1),
        kappaMin h normF σ B N T Ω ≤
          bandDetParam h (T ⟨jstar.1 + 1, by omega⟩) (Ω ⟨jstar.1 + 1, by omega⟩)
            normF σ B N T jstar := by
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast (by have := two_le_centralBinom hN; omega : 0 < (2 * N).choose N)
  have hden_pos : 0 < σ * Real.sqrt (2 * ((2 * N).choose N : ℝ)) := by positivity
  by_cases hne : (Finset.univ : Finset (Fin (D - 1))).Nonempty
  · have hTmax_pos : 0 < tailMaxPeriod T := by
      have ⟨j₀, _⟩ := hne
      refine (hT j₀).trans_le ?_
      rw [tailMaxPeriod, dite_eq_left hne]
      exact Finset.le_sup' (fun j : Fin (D - 1) ↦ T ⟨j.1 + 1, by omega⟩) (Finset.mem_univ j₀)
    have hnum_pos : 0 < h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ N * normF := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (D - 1) ↦ T ⟨j.1 + 1, by omega⟩ * Ω ⟨j.1 + 1, by omega⟩)
      rw [tailMaxPeriodBandwidth, dite_eq_left hne, hj₀]
      exact sub_pos.mpr (hcond2 ⟨j₀.1 + 1, by omega⟩)
    refine ⟨mul_pos (div_pos hnum_pos hden_pos) (Real.sqrt_pos.mpr (by positivity)), fun jstar ↦ ?_⟩
    have hle_prod : T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ ≤
        tailMaxPeriodBandwidth T Ω := by
      rw [tailMaxPeriodBandwidth, dite_eq_left hne]
      exact Finset.le_sup' (fun j : Fin (D - 1) ↦ T ⟨j.1 + 1, by omega⟩ * Ω ⟨j.1 + 1, by omega⟩)
        (Finset.mem_univ jstar)
    have hnum_le : h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ N * normF ≤
        h / 2 - (T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 +
          1, by omega⟩ * Real.exp 1) ^ N * normF := by
      have hnn : 0 ≤ T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ * Real.exp 1 :=
        mul_nonneg (mul_nonneg (hT jstar).le (hΩ _)) (Real.exp_nonneg 1)
      have hpow := pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_right hle_prod (Real.exp_nonneg 1)) N
      linarith [mul_le_mul_of_nonneg_right hpow hnorm]
    have hsqrt_le : Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2)) ≤
        ∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) := by
      have hcard : (Finset.univ.erase jstar : Finset (Fin (D - 1))).card = D - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ jstar), Finset.card_fin]; omega
      calc Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2))
          = (Real.sqrt (B / tailMaxPeriod T)) ^ (D - 2) := by
            rw [← div_pow, sqrt_pow_nonneg (div_pos hB_pos hTmax_pos).le (D - 2)]
        _ = ∏ _j ∈ Finset.univ.erase jstar, Real.sqrt (B / tailMaxPeriod T) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) :=
            prod_le_prod_nonneg _ _ _ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦
              Real.sqrt_le_sqrt <| div_le_div_of_nonneg_left hB_pos.le (hT j) (by
                rw [tailMaxPeriod, dite_eq_left hne]
                exact Finset.le_sup' (fun i : Fin (D - 1) ↦ T ⟨i.1 + 1, by omega⟩)
                  (Finset.mem_univ j))
    rw [kappaMin_def, bandDetParam_def]
    exact mul_le_mul (div_le_div_of_nonneg_right hnum_le hden_pos.le) hsqrt_le
      (Real.sqrt_nonneg _) (div_nonneg (hnum_pos.le.trans hnum_le) hden_pos.le)
  · have hD1 : D - 2 = 0 := by
      have hem : IsEmpty (Fin (D - 1)) := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne; exact hne
      have hcard0 : Fintype.card (Fin (D - 1)) = 0 := Fintype.card_eq_zero_iff.mpr hem
      simp only [Fintype.card_fin] at hcard0
      omega
    refine ⟨?_, fun jstar ↦ False.elim (hne ⟨jstar, Finset.mem_univ jstar⟩)⟩
    rw [kappaMin_def, tailMaxPeriodBandwidth, tailMaxPeriod,
      dite_eq_right hne, dite_eq_right hne, hD1,
      zero_mul, zero_pow (by omega : N ≠ 0), zero_mul, sub_zero, pow_zero, pow_zero, div_one,
      Real.sqrt_one, mul_one]
    exact div_pos (half_pos hh) hden_pos

/-- **Theorem 3 (`\label{th:noisy_input_rec}`, `1script.tex:614-635`)**:
under i.i.d. `𝒩(0, σ²)` noise `η` and the hypotheses of Theorem 2, exact residual and unwrapped
sample recovery holds simultaneously over the zero-based sample grid `sampleBox K₁ B_max N_B` with
probability strictly exceeding `(1 - exp(-C²))^(K₁ ∏ B_max) * (1 - exp(-κ_min²))^(∏ B_max)`. -/
theorem th_noisy_input_rec {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h σ : ℝ} (hB_pos : 0 < B) (hσ : 0 < σ)
    {T : Fin D → ℝ} {N_B B_max : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hB_max : ∀ j : Fin (D - 1), 1 ≤ B_max j) (K₁ : ℕ)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hcond1 : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hcond2 : ∀ d : Fin D, (T d * Ω d * Real.exp 1) ^ N * supNorm f < h / 2)
    (hcond3 : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    (hcond4 : ∀ j : Fin (D - 1), ((N : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B)
    {η : (Fin D → ℤ) → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (1 - Real.exp (-(foldDetParam h (T 0) (Ω 0) (supNorm f) σ B N T) ^ 2)) ^
        (K₁ * ∏ j : Fin (D - 1), B_max j) *
      (1 - Real.exp (-(kappaMin h (supNorm f) σ B N T Ω) ^ 2)) ^
        (∏ j : Fin (D - 1), B_max j) <
      P.real {ω | ∀ k ∈ sampleBox K₁ B_max N_B,
        reconstructRelResidual B h N T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          moduloResidualMD V B lam h f (latticePoint V T k) -
            h * (bandInitConst V B lam h f 0 : ℝ) ∧
        reconstructSamples B h N T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          f (latticePoint V T k) - h * (bandInitConst V B lam h f 0 : ℝ) + η k ω} := by
  classical
  have hvar := intraBandVar_lt_of_mul_lt hV hΩ hB_pos hf hcond1
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := hvar.trans_le (min_le_left _ _); linarith
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast (by have := two_le_centralBinom hN; omega : 0 < (2 * N).choose N)
  set C : ℝ := foldDetParam h (T 0) (Ω 0) (supNorm f) σ B N T
  set κmin : ℝ := kappaMin h (supNorm f) σ B N T Ω
  set M_B : ℕ := ∏ j : Fin (D - 1), B_max j
  have hMB_pos : 1 ≤ M_B := Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hB_max j)
  have hC_pos : 0 < C := by
    dsimp only [C]; rw [foldDetParam_def]
    exact mul_pos (div_pos (sub_pos.mpr (hcond2 0)) (by positivity))
      (Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (div_pos hB_pos (hT j)))
  obtain ⟨hκ_pos, hκ_le⟩ := kappaMin_pos_and_le_bandDetParam hΩ hB_pos hh hσ (supNorm_nonneg f)
    hT hN hcond2
  let Jfold : Finset ((Fin (D - 1) → ℤ) × ℤ) :=
    bandBox B_max ×ˢ Finset.Icc (1 : ℤ) ((K₁ : ℤ) - 1)
  let Jband : Finset (Fin (D - 1) → ℤ) := (bandBox B_max).erase 0
  let J := Jfold.disjSum Jband
  let u : Fin D → ℝ := fun d ↦ h / 2 - (T d * Ω d * Real.exp 1) ^ N * supNorm f
  let ψ : ((Fin (D - 1) → ℤ) × ℤ) ⊕ (Fin (D - 1) → ℤ) → (Fin D → ℤ) → ℝ := fun e ↦
    match e with
    | Sum.inl p => foldFilter B T N p.1 p.2
    | Sum.inr v =>
      if hv : v ≠ 0 then bandFilter B T N (treeParent v hv) v (lastNonzeroAxis v hv) else 0
  let supp : ((Fin (D - 1) → ℤ) × ℤ) ⊕ (Fin (D - 1) → ℤ) → Finset (Fin D → ℤ) := fun e ↦
    match e with
    | Sum.inl p => foldFilterSupport N_B N p.1 p.2
    | Sum.inr v =>
      if hv : v ≠ 0 then bandFilterSupport N_B N (treeParent v hv) v (lastNonzeroAxis v hv) else ∅
  let τ : ((Fin (D - 1) → ℤ) × ℤ) ⊕ (Fin (D - 1) → ℤ) → ℝ := fun e ↦
    match e with
    | Sum.inl _ => u 0
    | Sum.inr v => if hv : v ≠ 0 then u ⟨(lastNonzeroAxis v hv).1 + 1, by omega⟩ else 1
  have hsupp : ∀ e ∈ J, ∀ k, k ∉ supp e → ψ e k = 0 := fun e he k hk ↦ by
    rcases e with p | v
    · exact foldFilter_eq_zero_of_notMem_support hT hB N p.1 p.2 hk
    · rcases Finset.mem_disjSum.mp he with ⟨_, _, h⟩ | ⟨w, hw, h⟩
      · exact absurd h (by simp)
      · cases h
        have hv : v ≠ 0 := (Finset.mem_erase.mp hw).1
        dsimp only [ψ, supp] at hk ⊢
        rw [dite_eq_left hv] at hk ⊢
        exact bandFilter_eq_zero_of_notMem_support
          (fun j hj ↦ Function.update_of_ne hj _ _) hT hB N hk
  have hroyen := measureReal_iInter_seqInner_lt_ge_prod h_indep hη J ψ supp τ hsupp
  rw [Finset.prod_disjSum] at hroyen
  have hfold_lb : ∀ p ∈ Jfold,
      1 - Real.exp (-(C ^ 2)) ≤ P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inl p))| < u 0} :=
    fun p _ ↦ by
      let vF : ℝ≥0 :=
        (((2 * N).choose N : ℝ≥0) / (totalBandSamples B T : ℝ≥0)) * ⟨σ ^ 2, sq_nonneg σ⟩
      have htot_pos : (0 : ℝ) < (totalBandSamples B T : ℝ) := by
        rw [cast_totalBandSamples_eq_prod_div hT hB]
        exact Finset.prod_pos fun j _ ↦ div_pos hB_pos (hT j)
      have hvF_pos : 0 < (vF : ℝ) := mul_pos (div_pos hcb_pos htot_pos) (sq_pos_of_pos hσ)
      have hlaw := hasLaw_seqInner_foldFilter (v := ⟨σ ^ 2, sq_nonneg σ⟩) h_indep hη hT hN_B hB
        N p.1 p.2
      have hg := measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal hlaw
        (NNReal.coe_ne_zero.mp hvF_pos.ne') (sub_pos.mpr (hcond2 0))
      have hsq : (u 0 / (Real.sqrt (vF : ℝ) * Real.sqrt 2)) ^ 2 = C ^ 2 := by
        dsimp only [C]
        rw [div_pow, mul_pow, Real.sq_sqrt hvF_pos.le, Real.sq_sqrt two_pos.le,
          foldDetParam_def, mul_pow, div_pow, mul_pow σ,
          Real.sq_sqrt (by positivity : 0 ≤ 2 * ((2 * N).choose N : ℝ)), ← Finset.prod_pow]
        have hpr : (∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) ^ 2) =
            (totalBandSamples B T : ℝ) := by
          rw [cast_totalBandSamples_eq_prod_div hT hB]
          exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (div_pos hB_pos (hT j)).le
        have hvval : (vF : ℝ) = (((2 * N).choose N : ℝ) / (totalBandSamples B T : ℝ)) * σ ^ 2 := rfl
        rw [hpr, hvval]; dsimp only [u]; field_simp [hcb_pos.ne', htot_pos.ne', hσ.ne']
      rw [hsq] at hg; exact hg.le
  have hband_lb : ∀ v ∈ Jband,
      1 - Real.exp (-(κmin ^ 2)) ≤
        P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inr v))| < τ (Sum.inr v)} := fun v hv_mem ↦ by
    have hv : v ≠ 0 := (Finset.mem_erase.mp hv_mem).1
    set jstar := lastNonzeroAxis v hv
    set dstar : Fin D := ⟨jstar.1 + 1, by omega⟩
    let vB : ℝ≥0 :=
      (((2 * N).choose N : ℝ≥0) / (faceBandSamples B T jstar : ℝ≥0)) * ⟨σ ^ 2, sq_nonneg σ⟩
    have hface_pos : (0 : ℝ) < (faceBandSamples B T jstar : ℝ) := by
      rw [cast_faceBandSamples_eq_prod_div jstar hT hB]
      exact Finset.prod_pos fun j _ ↦ div_pos hB_pos (hT j)
    have hvB_pos : 0 < (vB : ℝ) := mul_pos (div_pos hcb_pos hface_pos) (sq_pos_of_pos hσ)
    have hNB_le : N + 1 ≤ N_B jstar := nat_succ_le_of_mul_lt_of_eq_mul (hT jstar) (hB jstar)
      (hcond4 jstar)
    have hlaw := hasLaw_seqInner_bandFilter (v := ⟨σ ^ 2, sq_nonneg σ⟩) h_indep hη
      (b := treeParent v hv) (bstar := v) (jstar := jstar)
      (by simp [treeParent, jstar]) (fun j hj ↦ Function.update_of_ne hj _ _)
      hT hN_B hB hNB_le
    have hg := measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal hlaw
      (NNReal.coe_ne_zero.mp hvB_pos.ne') (sub_pos.mpr (hcond2 dstar))
    have hsq : (u dstar / (Real.sqrt (vB : ℝ) * Real.sqrt 2)) ^ 2 =
        (bandDetParam h (T dstar) (Ω dstar) (supNorm f) σ B N T jstar) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hvB_pos.le, Real.sq_sqrt two_pos.le,
        bandDetParam_def, mul_pow, div_pow, mul_pow σ,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * ((2 * N).choose N : ℝ)), ← Finset.prod_pow]
      have hpr : (∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) ^ 2) =
          (faceBandSamples B T jstar : ℝ) := by
        rw [cast_faceBandSamples_eq_prod_div jstar hT hB]
        exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (div_pos hB_pos (hT j)).le
      have hvval : (vB : ℝ) = (((2 * N).choose N : ℝ) / (faceBandSamples B T jstar : ℝ)) * σ ^ 2 :=
        rfl
      rw [hpr, hvval]; dsimp only [u]; field_simp [hcb_pos.ne', hface_pos.ne', hσ.ne']
    rw [hsq] at hg
    have hmono : 1 - Real.exp (-(κmin ^ 2)) ≤
        1 - Real.exp (-((bandDetParam h (T dstar) (Ω dstar) (supNorm f) σ B N T jstar) ^ 2)) := by
      have hle2 : κmin ^ 2 ≤ (bandDetParam h (T dstar) (Ω dstar) (supNorm f) σ B N T jstar) ^ 2 :=
        pow_le_pow_left₀ hκ_pos.le (hκ_le jstar) 2
      linarith [Real.exp_le_exp.mpr (neg_le_neg hle2)]
    dsimp only [ψ, τ]
    rw [dite_eq_left hv, dite_eq_left hv]
    exact hmono.trans hg.le
  have h1C_pos : 0 < 1 - Real.exp (-(C ^ 2)) := by
    have : Real.exp (-(C ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hC_pos))
    linarith
  have h1C_le : 1 - Real.exp (-(C ^ 2)) ≤ 1 := by linarith [Real.exp_pos (-(C ^ 2))]
  have h1κ_pos : 0 < 1 - Real.exp (-(κmin ^ 2)) := by
    have : Real.exp (-(κmin ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hκ_pos))
    linarith
  have h1κ_lt : 1 - Real.exp (-(κmin ^ 2)) < 1 := by linarith [Real.exp_pos (-(κmin ^ 2))]
  have hcard_box : (bandBox B_max).card = M_B := by
    rw [bandBox, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  have h0_mem : (0 : Fin (D - 1) → ℤ) ∈ bandBox B_max :=
    mem_bandBox_iff.mpr fun j ↦ ⟨le_rfl, by rw [Pi.zero_apply]; exact_mod_cast hB_max j⟩
  have hcard_band : Jband.card = M_B - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hcard_box]
  have hcard_fold : Jfold.card ≤ K₁ * M_B := by
    rw [Finset.card_product, hcard_box, Int.card_Icc, mul_comm]
    exact Nat.mul_le_mul_right M_B (by omega)
  have hprod_fold : (1 - Real.exp (-(C ^ 2))) ^ (K₁ * M_B) ≤
      ∏ p ∈ Jfold, P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inl p))| < u 0} := by
    calc (1 - Real.exp (-(C ^ 2))) ^ (K₁ * M_B)
        ≤ (1 - Real.exp (-(C ^ 2))) ^ Jfold.card :=
          pow_le_pow_of_le_one h1C_pos.le h1C_le hcard_fold
      _ = ∏ _p ∈ Jfold, (1 - Real.exp (-(C ^ 2))) := (Finset.prod_const _).symm
      _ ≤ _ := prod_le_prod_nonneg _ _ _ (fun _ _ ↦ h1C_pos.le) hfold_lb
  have hprod_band : (1 - Real.exp (-(κmin ^ 2))) ^ M_B <
      ∏ v ∈ Jband, P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inr v))| < τ (Sum.inr v)} := by
    have hlt_pow : (1 - Real.exp (-(κmin ^ 2))) ^ M_B < (1 - Real.exp (-(κmin ^ 2))) ^ (M_B - 1) :=
      pow_lt_pow_right_of_lt_one₀ h1κ_pos h1κ_lt (by omega)
    calc (1 - Real.exp (-(κmin ^ 2))) ^ M_B
        < (1 - Real.exp (-(κmin ^ 2))) ^ Jband.card := by rwa [hcard_band]
      _ = ∏ _v ∈ Jband, (1 - Real.exp (-(κmin ^ 2))) := (Finset.prod_const _).symm
      _ ≤ _ := prod_le_prod_nonneg _ _ _ (fun _ _ ↦ h1κ_pos.le) hband_lb
  have hsub : (⋂ e ∈ J, {ω | |seqInner (fun k ↦ η k ω) (ψ e)| < τ e}) ⊆
      {ω | ∀ k ∈ sampleBox K₁ B_max N_B,
        reconstructRelResidual B h N T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          moduloResidualMD V B lam h f (latticePoint V T k) -
            h * (bandInitConst V B lam h f 0 : ℝ) ∧
        reconstructSamples B h N T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          f (latticePoint V T k) - h * (bandInitConst V B lam h f 0 : ℝ) + η k ω} := by
    intro ω hω k hk
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω
    obtain ⟨⟨hk0_ge, hk0_lt⟩, hktail⟩ := mem_sampleBox_iff.mp hk
    set b : Fin (D - 1) → ℤ := bandOfTail B (tailScaledVec T (tailIntCoords k))
    have hb_box : b ∈ bandBox B_max := mem_bandBox_iff.mpr fun j ↦ by
      have hNB_pos : (0 : ℝ) < (N_B j : ℝ) := by exact_mod_cast hN_B j
      have hb_eq : b j = ⌊(k ⟨j.1 + 1, by omega⟩ : ℝ) / (N_B j : ℝ)⌋ := by
        simp only [b, bandOfTail_apply, tailScaledVec_apply, tailIntCoords_apply, hB j]
        congr 1; field_simp [(hT j).ne', hNB_pos.ne']
      obtain ⟨hlo, hhi⟩ := hktail j
      rw [hb_eq]
      refine ⟨Int.floor_nonneg.mpr (div_nonneg (by exact_mod_cast hlo) hNB_pos.le),
        Int.floor_lt.mpr ?_⟩
      rw [div_lt_iff₀ hNB_pos]; exact_mod_cast hhi
    have hm_rel : reconstructRelInitConst B h N T
        (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) b =
        bandInitConst V B lam h f b - bandInitConst V B lam h f 0 := by
      refine reconstructRelInitConst_eq hV hΩ hB_pos hT hN_B hB hN hcond4 hf hcond1 b
        (fun t _ s hs ↦ ?_)
          (fun t hlt _ _ ↦ absurd (mem_bandBox_iff.mp hb_box t).1 (not_le.mpr hlt))
      let v : Fin (D - 1) → ℤ := prefixBand b t ((s : ℤ) + 1)
      have hv_ne : v ≠ 0 := fun hz ↦ by
        have : v t = 0 := by simp [hz]
        simp [v] at this; omega
      have haxis_eq : lastNonzeroAxis v hv_ne = t := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
          have hne0 : v j ≠ 0 := (Finset.mem_filter.mp hj).2
          by_contra hlt; have : t.1 < j.1 := not_le.mp hlt
          exact hne0 (by simp [v, prefixBand, show ¬ j.1 < t.1 by omega,
            show j ≠ t from fun h ↦ by subst h; omega])
        · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simp [v]; omega⟩)
      have hpar_eq : treeParent v hv_ne = prefixBand b t (s : ℤ) := by
        ext j; by_cases hj : j = t
        · subst hj; simp [treeParent, haxis_eq, v]
        · rw [treeParent, Function.update_of_ne (by rwa [haxis_eq])]
          exact (prefixBand_step_eq_ne b t _ _ hj).symm
      have hv_mem : v ∈ Jband := Finset.mem_erase.mpr ⟨hv_ne, mem_bandBox_iff.mpr fun j ↦ by
        obtain ⟨h0j, hBj⟩ := mem_bandBox_iff.mp hb_box j
        dsimp only [v, prefixBand]; split_ifs with h1 h2
        · exact ⟨h0j, hBj⟩
        · subst h2; exact ⟨by omega, by omega⟩
        · exact ⟨le_rfl, by have := hB_max j; omega⟩⟩
      have hbound := hω (Sum.inr v) (Finset.mem_disjSum.mpr (Or.inr ⟨v, hv_mem, rfl⟩))
      dsimp only [ψ, τ] at hbound
      rw [dite_eq_left hv_ne, dite_eq_left hv_ne, hpar_eq] at hbound
      have hband_eq :
          bandFilter B T N (prefixBand b t (s : ℤ)) v (lastNonzeroAxis v hv_ne) =
            bandFilter B T N (prefixBand b t (s : ℤ)) (prefixBand b t ((s : ℤ) + 1)) t := by
        rw [haxis_eq]
      have hu_eq :
          u ⟨(lastNonzeroAxis v hv_ne).1 + 1, by omega⟩ = u ⟨t.1 + 1, by omega⟩ := by
        congr 1; exact Fin.ext (by simp [haxis_eq])
      rw [hband_eq, hu_eq] at hbound
      exact hbound
    have hfold : reconstructPosFoldSum B h N T
        (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) b (k 0) =
        ∑ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h f b),
          if ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ k 0
          then (foldSignMD V B lam h f b r : ℝ) else 0 :=
      reconstructPosFoldSum_eq hV hΩ hB_pos hT₀ hT hN_B hB hN hf hvar hcond3 b hk0_ge fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        have hto : ((k 0).toNat : ℤ) = k 0 := Int.toNat_of_nonneg hk0_ge
        exact hω (Sum.inl (b, m)) (Finset.mem_disjSum.mpr
          (Or.inl ⟨(b, m), Finset.mem_product.mpr ⟨hb_box, Finset.mem_Icc.mpr ⟨hm1, by omega⟩⟩,
            rfl⟩))
    have hres : reconstructRelResidual B h N T
        (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
        moduloResidualMD V B lam h f (latticePoint V T k) -
          h * (bandInitConst V B lam h f 0 : ℝ) := by
      dsimp only [reconstructRelResidual]
      change h * ((reconstructRelInitConst B h N T _ b : ℝ) +
        (if 0 ≤ k 0 then reconstructPosFoldSum B h N T _ b (k 0) else _)) = _
      rw [hm_rel, ite_eq_left_iff.mpr fun hnot ↦ absurd hk0_ge hnot, hfold,
        moduloResidualMD_latticePoint_eq_sum_ceil_of_nonneg hV hB_pos hT₀ f hk0_ge]
      push_cast; ring
    refine ⟨hres, ?_⟩
    rw [reconstructSamples_def, hres, moduloResidualMD_def]; ring
  have hprod_lt : (1 - Real.exp (-(C ^ 2))) ^ (K₁ * M_B) * (1 - Real.exp (-(κmin ^ 2))) ^ M_B <
      (∏ p ∈ Jfold, P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inl p))| < u 0}) *
        (∏ v ∈ Jband, P.real {ω | |seqInner (fun k ↦ η k ω) (ψ (Sum.inr v))| < τ (Sum.inr v)}) :=
    mul_lt_mul' hprod_fold hprod_band (pow_nonneg h1κ_pos.le _)
      (lt_of_lt_of_le (pow_pos h1C_pos _) hprod_fold)
  exact lt_of_lt_of_le (lt_of_lt_of_le hprod_lt hroyen) (by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

/-- At `N = 1`, Theorem 3 holds verbatim with the paper's `√(2^(1+1))` denominator in both `C`
and `κ_min` (`1script.tex:618-623`). -/
theorem th_noisy_input_rec_N_one {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h σ : ℝ} (hB_pos : 0 < B) (hσ : 0 < σ)
    {T : Fin D → ℝ} {N_B B_max : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hB_max : ∀ j : Fin (D - 1), 1 ≤ B_max j) (K₁ : ℕ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hcond1 : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hcond2 : ∀ d : Fin D, (T d * Ω d * Real.exp 1) ^ 1 * supNorm f < h / 2)
    (hcond3 : ((1 : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    (hcond4 : ∀ j : Fin (D - 1), ((1 : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B)
    {η : (Fin D → ℤ) → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (1 - Real.exp (-(((h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ 1 * supNorm f) /
        (σ * Real.sqrt ((2 : ℝ) ^ (1 + 1))) *
        ∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩)) ^ 2))) ^
        (K₁ * ∏ j : Fin (D - 1), B_max j) *
      (1 - Real.exp (-(((h / 2 - (tailMaxPeriodBandwidth T Ω * Real.exp 1) ^ 1 * supNorm f) /
        (σ * Real.sqrt ((2 : ℝ) ^ (1 + 1))) *
        Real.sqrt (B ^ (D - 2) / (tailMaxPeriod T) ^ (D - 2))) ^ 2))) ^
        (∏ j : Fin (D - 1), B_max j) <
      P.real {ω | ∀ k ∈ sampleBox K₁ B_max N_B,
        reconstructRelResidual B h 1 T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          moduloResidualMD V B lam h f (latticePoint V T k) -
            h * (bandInitConst V B lam h f 0 : ℝ) ∧
        reconstructSamples B h 1 T
          (fun j ↦ moduloHysteresisMD V B lam h f (latticePoint V T j) + η j ω) k =
          f (latticePoint V T k) - h * (bandInitConst V B lam h f 0 : ℝ) + η k ω} := by
  simpa only [← foldDetParam_one, ← kappaMin_one] using
    th_noisy_input_rec hV hΩ hB_pos hσ hT₀ hT hN_B hB hB_max K₁ le_rfl hf hcond1 hcond2
      (by simpa only [Nat.cast_one] using hcond3)
      (fun j ↦ by simpa only [Nat.cast_one] using hcond4 j) h_indep hη

/-- For `D ≥ 3`, as the per-axis tail sample count `n → ∞` (with `B = n * T_d` for `d ≥ 2`), the
Theorem 3 probability lower bound converges to `1` for any fixed noise level `σ > 0`. -/
theorem tendsto_noisy_input_rec_prob_one {D : ℕ} (hD : 3 ≤ D) {N : ℕ} (hN : 1 ≤ N)
    {h T₁ normF σ B : ℝ} (hB_pos : 0 < B) (hh : 0 < h) (hσ : 0 < σ) (hnorm : 0 ≤ normF)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    (hnum : 0 < h / 2 - (T₁ * Ω ⟨0, by omega⟩ * Real.exp 1) ^ N * normF)
    (K₁ : ℕ) (B_max : Fin (D - 1) → ℕ)
    {Tseq : ℕ → Fin D → ℝ}
    (hTseq : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (D - 1),
      0 < Tseq n ⟨j.1 + 1, by omega⟩ ∧ B = (n : ℝ) * Tseq n ⟨j.1 + 1, by omega⟩) :
    Tendsto (fun n : ℕ ↦
      (1 - Real.exp (-(foldDetParam h T₁ (Ω ⟨0, by omega⟩) normF σ B N (Tseq n)) ^ 2)) ^
          (K₁ * ∏ j : Fin (D - 1), B_max j) *
        (1 - Real.exp (-(kappaMin h normF σ B N (Tseq n) Ω) ^ 2)) ^
          (∏ j : Fin (D - 1), B_max j)) atTop (nhds 1) := by
  have : NeZero D := ⟨by omega⟩
  have hfold_err : Tendsto (fun n : ℕ ↦
      Real.exp (-(foldDetParam h T₁ (Ω 0) normF σ B N (Tseq n)) ^ 2)) atTop (nhds 0) :=
    tendsto_fold_det_err_zero (by omega : 2 ≤ D) hσ hnum hTseq
  have hne : (Finset.univ : Finset (Fin (D - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Ωmax : ℝ := Finset.univ.sup' hne fun j : Fin (D - 1) ↦ Ω ⟨j.1 + 1, by omega⟩
  have hΩmax_nn : 0 ≤ Ωmax := (hΩ ⟨1, by omega⟩).trans
    (Finset.le_sup' (fun j : Fin (D - 1) ↦ Ω ⟨j.1 + 1, by omega⟩) (Finset.mem_univ ⟨0, by omega⟩))
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast (by have := two_le_centralBinom hN; omega : 0 < (2 * N).choose N)
  have hden_pos : 0 < σ * Real.sqrt (2 * ((2 * N).choose N : ℝ)) := by positivity
  have hT_eq : ∀ n : ℕ, 1 ≤ n → tailMaxPeriod (Tseq n) = B / (n : ℝ) := fun n hn ↦ by
    rw [tailMaxPeriod, dite_eq_left hne]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · obtain ⟨_, hBj⟩ := hTseq n hn j; rw [hBj, mul_div_cancel_left₀ _ (by positivity)]
    · obtain ⟨_, hBj⟩ := hTseq n hn ⟨0, by omega⟩
      calc B / (n : ℝ) = Tseq n ⟨1, by omega⟩ := by rw [hBj, mul_div_cancel_left₀ _ (by positivity)]
        _ ≤ _ := Finset.le_sup' (fun j : Fin (D - 1) ↦ Tseq n ⟨j.1 + 1, by omega⟩)
            (Finset.mem_univ ⟨0, by omega⟩)
  have hTΩ_le : ∀ n : ℕ, 1 ≤ n → tailMaxPeriodBandwidth (Tseq n) Ω ≤ (B / (n : ℝ)) * Ωmax :=
    fun n hn ↦ by
      rw [tailMaxPeriodBandwidth, dite_eq_left hne]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      obtain ⟨_, hBj⟩ := hTseq n hn j
      have hTj : Tseq n ⟨j.1 + 1, by omega⟩ = B / (n : ℝ) := by
        rw [hBj, mul_div_cancel_left₀ _ (by positivity)]
      rw [hTj]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i : Fin (D - 1) ↦ Ω ⟨i.1 + 1, by omega⟩) (Finset.mem_univ j))
        (by positivity)
  have hpow0 : Tendsto (fun n : ℕ ↦ ((B / (n : ℝ)) * Ωmax * Real.exp 1) ^ N * normF)
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ ((B / (n : ℝ)) * Ωmax * Real.exp 1) ^ N * normF) atTop
        (nhds (((0 : ℝ) * Ωmax * Real.exp 1) ^ N * normF)) :=
      (((hinv.mul_const Ωmax).mul_const (Real.exp 1)).pow N).mul_const normF
    simpa [zero_pow (by omega : N ≠ 0)] using h1
  have hev_num : ∀ᶠ n : ℕ in atTop,
      h / 4 ≤ h / 2 - (tailMaxPeriodBandwidth (Tseq n) Ω * Real.exp 1) ^ N * normF := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hpow0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < h / 4))] with n hn hlt
    have hnn : 0 ≤ tailMaxPeriodBandwidth (Tseq n) Ω * Real.exp 1 := by
      rw [tailMaxPeriodBandwidth, dite_eq_left hne]
      obtain ⟨hT0, _⟩ := hTseq n hn ⟨0, by omega⟩
      exact mul_nonneg ((mul_nonneg hT0.le (hΩ ⟨1, by omega⟩)).trans
        (Finset.le_sup' (fun j : Fin (D - 1) ↦ Tseq n ⟨j.1 + 1, by omega⟩ * Ω ⟨j.1 + 1, by omega⟩)
          (Finset.mem_univ ⟨0, by omega⟩))) (Real.exp_nonneg 1)
    have hle_p := pow_le_pow_left₀ hnn
      (mul_le_mul_of_nonneg_right (hTΩ_le n hn) (Real.exp_nonneg 1)) N
    have hle_m := mul_le_mul_of_nonneg_right hle_p hnorm
    linarith [Set.mem_Iio.mp hlt]
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hκ_atTop : Tendsto (fun n : ℕ ↦ kappaMin h normF σ B N (Tseq n) Ω) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hsqrt_atTop.const_mul_atTop
      (div_pos (by linarith : 0 < h / 4) hden_pos))
    filter_upwards [Filter.eventually_ge_atTop 1, hev_num] with n hn hnum_n
    rw [kappaMin_def, hT_eq n hn, ← div_pow, div_div_cancel₀ hB_pos.ne',
      sqrt_pow_nonneg (Nat.cast_nonneg n)]
    have hpow_ge : Real.sqrt (n : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ (D - 2) :=
      le_self_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
        (by omega : D - 2 ≠ 0)
    exact mul_le_mul (div_le_div_of_nonneg_right hnum_n hden_pos.le) hpow_ge
      (Real.sqrt_nonneg _) (div_nonneg (by linarith) hden_pos.le)
  have hκ_err : Tendsto (fun n : ℕ ↦ Real.exp (-(kappaMin h normF σ B N (Tseq n) Ω) ^ 2))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
      ((tendsto_pow_atTop two_ne_zero).comp hκ_atTop))
  have h1 : Tendsto (fun n : ℕ ↦
      (1 - Real.exp (-(foldDetParam h T₁ (Ω 0) normF σ B N (Tseq n)) ^ 2)) ^
        (K₁ * ∏ j : Fin (D - 1), B_max j)) atTop (nhds ((1 - (0 : ℝ)) ^ _)) :=
    (tendsto_const_nhds.sub hfold_err).pow _
  have h2 : Tendsto (fun n : ℕ ↦
      (1 - Real.exp (-(kappaMin h normF σ B N (Tseq n) Ω) ^ 2)) ^
        (∏ j : Fin (D - 1), B_max j)) atTop (nhds ((1 - (0 : ℝ)) ^ _)) :=
    (tendsto_const_nhds.sub hκ_err).pow _
  simpa using h1.mul h2

end NoisyReconstruction

/-! ### 5. One-Based Grid Counterexample and Non-Vacuity Witness -/

section CounterexampleAndNonVacuity

/-- Joint non-vacuity witness for Theorem 2 (`th_input_rec`), its continuous Nyquist corollary
(`th_input_rec_continuous`), and Theorem 3 (`th_noisy_input_rec`): there exists a nonzero 2D
bandlimited signal `f ∈ PW_{I_2, (1, 1)}` satisfying every hypothesis simultaneously with
`B = 1/100`, `λ = 1`, `h = 1/2`, `N = 1`, `T = (1/300, 1/300)`, `N_B = (3,)`, `K₁ = 4`,
`B_max = (2,)`. -/
theorem th_input_rec_and_noisy_nonvacuity :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1 / 100
    let lam : ℝ := 1
    let h : ℝ := 1 / 2
    let T : Fin 2 → ℝ := fun _ ↦ 1 / 300
    let N_B : Fin 1 → ℕ := fun _ ↦ 3
    let B_max : Fin 1 → ℕ := fun _ ↦ 2
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      f ≠ 0 ∧
      IsUnit V.det ∧
      (∀ d, 0 < Ω d) ∧
      0 < B ∧
      0 < T 0 ∧
      (∀ j : Fin 1, 0 < T ⟨j.1 + 1, by omega⟩) ∧
      (∀ j : Fin 1, 1 ≤ N_B j) ∧
      (∀ j : Fin 1, B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) ∧
      (∀ j : Fin 1, 1 ≤ B_max j) ∧
      (∀ d : Fin 2, T d ≤ Real.pi / Ω d) ∧
      IsLatticePaleyWiener V Ω f ∧
      supNorm f * (B * Real.sqrt (2 : ℝ)) *
        ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin 2))‖ < min (h / 2) (2 * lam - 3 * h) ∧
      (∀ d : Fin 2, (T d * Ω d * Real.exp 1) ^ 1 * supNorm f < h / 2) ∧
      ((1 : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h ∧
      (∀ j : Fin 1, ((1 : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B) := by
  intro V Ω B lam h T N_B B_max
  obtain ⟨f, b, bstar, hf, hcond1, hdiff, _, _, hstep, _⟩ := mb_det_missing_parity_counterexample
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    subst hf0
    have hconst : ∀ b' : Fin 1 → ℤ, bandInitConst V B lam h 0 b' = ⌊(0 + lam) / h⌋ - 1 :=
      fun b' ↦ by
        dsimp only [V, B, lam, h]; rw [bandInitConst_def]
        have himg : ((fun xbar ↦ firstSlice (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xbar 0) ''
            rectBand (1 / 100) b') = {0} := by
          ext y; simp only [Set.mem_image, Set.mem_singleton_iff, firstSlice_def,
            latticePullback_apply, Pi.zero_apply]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
            fun hy ↦ ⟨bandOrigin (1 / 100) b',
              bandOrigin_mem_rectBand (D := 2) (by norm_num) b', hy.symm⟩⟩
        rw [himg, csInf_singleton]
    have h1 := hconst b
    have h2 := hconst bstar
    dsimp only [V, B, lam, h] at h1 h2; omega
  have hcond2 : ∀ d : Fin 2, (T d * Ω d * Real.exp 1) ^ 1 * supNorm f < h / 2 := fun d ↦ by
    simpa [T, Ω, h] using hdiff
  have hcond3 : ((1 : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h := by
    have hsn_nn : 0 ≤ supNorm f := supNorm_nonneg f
    have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have h2 := hcond2 0
    simp only [T, Ω, h, pow_one, mul_one, one_mul] at h2 ⊢
    nlinarith
  exact ⟨f, hf_ne, by simp [V], fun _ ↦ by norm_num [Ω], by norm_num [B], by norm_num [T],
    fun _ ↦ by norm_num [T], fun _ ↦ by norm_num [N_B], fun _ ↦ by norm_num [B, N_B, T],
    fun _ ↦ by norm_num [B_max], fun _ ↦ by
      simp only [T, Ω, div_one]; linarith [Real.pi_gt_three],
    hf, hcond1, hcond2, hcond3, fun _ ↦ by norm_num [T, B]⟩

/-- Concrete counterexample to the literal 1-based sample box `{1, ..., K_max^d}` in
`1script.tex:616`: for `D = 2`, `V = I_2`, `Ω = (1, 1)`, `B = 1/100`, `λ = 1`, `h = 1/2`,
`T = (1/300, 1/300)`, `N_B = (3,)`, `B_max = (2,)`, `K_max = (4, 6)`, `N = 1`, there exists a
nonzero `f ∈ PW_{V, Ω}` satisfying every hypothesis `(32)-(35)` of Theorem 3 (`1script.tex:593-596`,
including `(N + 1) T_d < B`), yet (1) every point in `bandFilterSupport` of `ψ_{0,1}` lies outside
the 1-based grid (having `k 0 = 0`), with a nonzero filter weight at `(0, 2)`, and (2) the sample
`(1, 6)` in the 1-based grid belongs to band `2 ∉ {0, 1}` while `(1, 0)` in band `0` is omitted. -/
theorem noisy_input_rec_one_based_grid_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1 / 100
    let lam : ℝ := 1
    let h : ℝ := 1 / 2
    let T : Fin 2 → ℝ := fun _ ↦ 1 / 300
    let N_B : Fin 1 → ℕ := fun _ ↦ 3
    let oneBasedBox : Set (Fin 2 → ℤ) :=
      {k | (1 ≤ k 0 ∧ k 0 ≤ 4) ∧ (1 ≤ k 1 ∧ k 1 ≤ 6)}
    (∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      f ≠ 0 ∧
      IsLatticePaleyWiener V Ω f ∧
      supNorm f * (B * Real.sqrt (2 : ℝ)) *
        ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin 2))‖ < min (h / 2) (2 * lam - 3 * h) ∧
      (∀ d : Fin 2, (T d * Ω d * Real.exp 1) ^ 1 * supNorm f < h / 2) ∧
      ((1 : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h ∧
      (∀ j : Fin 1, ((1 : ℝ) + 1) * T ⟨j.1 + 1, by omega⟩ < B)) ∧
      (∀ k ∈ bandFilterSupport N_B 1 (fun _ ↦ 0) (fun _ ↦ 1) 0, k ∉ oneBasedBox) ∧
      bandFilter B T 1 (fun _ ↦ 0) (fun _ ↦ 1) 0 (joinIntCoords 0 (fun _ ↦ 2)) ≠ 0 ∧
      (joinIntCoords 1 (fun _ ↦ 6) ∈ oneBasedBox ∧
        bandOfTail B (tailScaledVec T (tailIntCoords (joinIntCoords 1 (fun _ ↦ 6)))) 0 = 2) ∧
      (joinIntCoords 1 (fun _ ↦ 0) ∉ oneBasedBox ∧
        bandOfTail B (tailScaledVec T (tailIntCoords (joinIntCoords 1 (fun _ ↦ 0)))) 0 = 0) := by
  intro V Ω B lam h T N_B oneBasedBox
  obtain ⟨f, hf_ne, _, _, _, _, _, _, _, _, _, hf, h1, h2, h3, h4⟩ :=
    th_input_rec_and_noisy_nonvacuity
  refine ⟨⟨f, hf_ne, hf, h1, h2, h3, h4⟩, fun k hk hmem ↦ ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hk0 : headIntCoord k = 0 := (mem_bandFilterSupport_iff.mp hk).1
    have hge : 1 ≤ k 0 := hmem.1.1
    rw [headIntCoord_def] at hk0; omega
  · have hT1 : (0 : ℝ) < T 1 := by norm_num [T]
    have hB1 : B = (3 : ℕ) * T 1 := by norm_num [B, T]
    have hmem0 : tailScaledVec T (fun _ : Fin 1 ↦ (2 : ℤ)) ∈ rectBand B (fun _ : Fin 1 ↦ (0 : ℤ)) :=
      mem_rectBand_iff.mpr fun j ↦ by fin_cases j; simp [B, T]; norm_num
    have hshift : bandBoundaryShift B T (fun _ ↦ 1) 0 = 2 := by
      rw [bandBoundaryShift_def, bandSampleCount_eq_of_mul hT1 hB1]; norm_num
    have hface : faceBandSamples B T 0 = 1 := by
      rw [faceBandSamples_def]; simp
    rw [bandFilter_def]; simp only [headIntCoord_joinIntCoords, tailIntCoords_joinIntCoords,
      true_and, hmem0, true_or, ↓reduceIte, hshift, sub_self, fwdDiffKernel_zero, hface,
      Nat.cast_one, div_one]
    norm_num
  · dsimp only [oneBasedBox]
    rw [Set.mem_ofPred_eq, joinIntCoords_apply_zero,
      show (1 : Fin 2) = ⟨(0 : Fin 1).1 + 1, by omega⟩ from rfl,
      joinIntCoords_apply_succ]
    norm_num
  · simp [bandOfTail_apply, B, T]; norm_num
  · intro hmem
    dsimp only [oneBasedBox] at hmem
    rw [Set.mem_ofPred_eq] at hmem
    have h1 := hmem.2.1
    rw [show (1 : Fin 2) = ⟨(0 : Fin 1).1 + 1, by omega⟩ from rfl, joinIntCoords_apply_succ] at h1
    omega
  · simp [bandOfTail_apply, B, T]

end CounterexampleAndNonVacuity

end Papers.arxiv_2209_06426
