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

public import Papers.arxiv_2209_06426.OperatorProperties
public import Papers.arxiv_2209_06426.GaussianFilters

/-!
# Multi-Dimensional Unlimited Sampling: Discontinuity Detection and Noise Comparison

Formalization of Section 4, Section 5.2, and Appendix proofs (`Proofs/FoldDet.tex`,
`Proofs/MbDet.tex`, `Proofs/InputRecClean.tex`) of `arXiv:2209.06426v1`:

1. **Finite-difference step identities & folding-time support (`\mathbb{S}_N`)**:
   exact evaluation of `N`-th forward differences against discrete Heaviside steps, `foldSupport`,
   noiseless/noisy threshold characterization (`abs_seqInner_noisy_foldFilter_ge_iff`),
   and exact identification of `foldSupport` with shifted ceiling windows
   `[⌈τ_{b,r}/T_1⌉ - N, ⌈τ_{b,r}/T_1⌉ - 1]` (`mem_foldSupport_iff_of_nonneg_of_sep`).
2. **Proposition 6 (`\label{prop:fold_det}`) & variance counterexample**:
   folding-time detection probability bound `prop_fold_det` with exact central binomial factor
   `2 * (2 * N).choose N`, and concrete `N = 2` counterexample
   (`fold_det_two_pow_bound_counterexample`) refuting the paper's `2^N` variance formula.
3. **Proposition 7 (`\label{prop:Mb_det}`) & parity counterexample**:
   inter-band offset step `bandInitStep`, deterministic recovery
   `bandInitConst_eq_add_bandInitStep`, concrete 2D `sinc` counterexample
   (`mb_det_missing_parity_counterexample`) refuting the main-text formula without `(-1)^N`,
   and detection probability bound `prop_Mb_det`.
4. **Section 5.2 comparison to line-by-line USF**:
   specialization at `N_d^B = 1` (`seqInner_foldFilter_eq_fwdDiff1D_of_one_sample`), variance
   comparison `usf_filtered_noise_std_ge`, and asymptotic error decay
   `tendsto_foldDetParam_atTop` / `tendsto_fold_det_err_zero`.

## Source notes

1. `\label{eq:noise3}` / `\label{prop:fold_det}` (`1script.tex:522`, `Proofs/FoldDet.tex:78`):
   the paper writes `2^(N+1)` instead of `2 * (2 * N).choose N` in the denominator of `C`
   (`foldDetParam`, `fold_det_two_pow_bound_counterexample`).
2. `\label{prop:Mb_det}` (`1script.tex:562`): the main text omits the alternating sign factor
   `(-1)^N` present in `Proofs/MbDet.tex:50` (`bandInitStep`,
   `mb_det_missing_parity_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Matrix Topology

private theorem seqInner_fwdDiffKernel_range (γ : ℤ → ℝ) (N : ℕ) (m : ℤ) :
    seqInner γ (fun k : ℤ ↦ fwdDiffKernel N (k - m)) =
      ∑ j ∈ Finset.range (N + 1), γ (m + (j : ℤ)) * fwdDiffKernel N (j : ℤ) := by
  rw [seqInner_eq_sum_of_support_subset _ _ ((Finset.range (N + 1)).image fun j : ℕ ↦ m + (j : ℤ))
    fun k hk ↦ ?_, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · by_cases h0 : k - m < 0
    · exact fwdDiffKernel_eq_zero_of_lt_zero h0
    · exact fwdDiffKernel_eq_zero_of_gt (lt_of_not_ge fun hle ↦ hk (Finset.mem_image.mpr
        ⟨(k - m).toNat, Finset.mem_range.mpr (by omega), by omega⟩))

/-! ### 1. Finite-Difference Step Identities & Fold Support (`\mathbb{S}_N`) -/

section FoldSupport

/-- When `m + N < c`, the `N`-th forward difference of the discrete step `k ↦ 1_{c ≤ k}` at `m`
vanishes identically. -/
theorem sum_fwdDiffKernel_step_of_lt (N : ℕ) {c m : ℤ} (h : m + (N : ℤ) < c) :
    ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjN : j ≤ N :=
    Finset.mem_range_succ_iff.mp hj; rw [ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]

/-- When `c ≤ m` and `1 ≤ N`, the `N`-th forward difference of the discrete step `k ↦ 1_{c ≤ k}`
at `m` vanishes identically. -/
theorem sum_fwdDiffKernel_step_of_le {N : ℕ} (hN : 1 ≤ N) {c m : ℤ} (h : c ≤ m) :
    ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0) = 0 := by
  have h1 : ∀ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0) =
        fwdDiffKernel N (j : ℤ) := fun j _ ↦ by rw [ite_eq_left_iff.mpr fun _ ↦ by omega, mul_one]
  rw [Finset.sum_congr rfl h1, sum_fwdDiffKernel_eq_zero hN]

/-- At the left window endpoint `m = c - N`, the discrete step forward difference equals `1`. -/
theorem sum_fwdDiffKernel_step_left (N : ℕ) (c : ℤ) :
    ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ (c - (N : ℤ)) + (j : ℤ) then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_range_succ, fwdDiffKernel_self, ite_eq_left_iff.mpr fun _ ↦ by omega, one_mul]
  have h0 : ∑ j ∈ Finset.range N,
      fwdDiffKernel N (j : ℤ) * (if c ≤ (c - (N : ℤ)) + (j : ℤ) then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjN : j < N :=
        Finset.mem_range.mp hj; rw [ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
  rw [h0, zero_add]

/-- At the right window endpoint `m = c - 1` (`1 ≤ N`), the discrete step forward difference equals
`(-1)^(N + 1)`. -/
theorem sum_fwdDiffKernel_step_right {N : ℕ} (hN : 1 ≤ N) (c : ℤ) :
    ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ (c - 1) + (j : ℤ) then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ (N + 1) := by
  have hzero := sum_fwdDiffKernel_eq_zero hN
  rw [Finset.sum_range_succ', Nat.cast_zero, fwdDiffKernel_zero] at hzero
  rw [Finset.sum_range_succ', Nat.cast_zero, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero,
    add_zero]
  have h1 : ∀ j ∈ Finset.range N,
      fwdDiffKernel N ((j + 1 : ℕ) : ℤ) *
        (if c ≤ (c - 1) + ((j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) =
        fwdDiffKernel N ((j + 1 : ℕ) : ℤ) :=
          fun j _ ↦ by rw [ite_eq_left_iff.mpr fun _ ↦ by omega, mul_one]
  rw [Finset.sum_congr rfl h1, pow_succ']; linarith

/-- Closed-form binomial evaluation of the upper tail sum `∑_{j=a}^N Δ^N[j]` for `1 ≤ a ≤ N`. -/
theorem sum_Icc_fwdDiffKernel_eq_choose {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ∑ j ∈ Finset.Icc a N, fwdDiffKernel N (j : ℤ) =
      (-1 : ℝ) ^ (N - a) * ((N - 1).choose (a - 1) : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 : ∑ j ∈ Finset.Icc a (M + 1), fwdDiffKernel (M + 1) (j : ℤ) =
      (∑ j ∈ Finset.Icc a (M + 1), fwdDiffKernel M ((j : ℤ) - 1)) -
        ∑ j ∈ Finset.Icc a (M + 1), fwdDiffKernel M (j : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ fwdDiffKernel_succ M (j : ℤ)
  have hshift : ∑ j ∈ Finset.Icc a (M + 1), fwdDiffKernel M ((j : ℤ) - 1) =
      ∑ i ∈ Finset.Icc (a - 1) M, fwdDiffKernel M (i : ℤ) :=
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
  have hhead : ∑ i ∈ Finset.Icc (a - 1) M, fwdDiffKernel M (i : ℤ) =
      fwdDiffKernel M ((a - 1 : ℕ) : ℤ) + ∑ i ∈ Finset.Icc a M, fwdDiffKernel M (i : ℤ) := by
    have hnot : a - 1 ∉ Finset.Icc a M := fun hm ↦ by rw [Finset.mem_Icc] at hm; omega
    have hunion : insert (a - 1) (Finset.Icc a M) = Finset.Icc (a - 1) M := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_insert hnot]
  have htail : ∑ j ∈ Finset.Icc a (M + 1), fwdDiffKernel M (j : ℤ) =
      (∑ i ∈ Finset.Icc a M, fwdDiffKernel M (i : ℤ)) + fwdDiffKernel M ((M + 1 : ℕ) : ℤ) := by
    have hnot : M + 1 ∉ Finset.Icc a M := fun hm ↦ by rw [Finset.mem_Icc] at hm; omega
    have hunion : insert (M + 1) (Finset.Icc a M) = Finset.Icc a (M + 1) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_insert hnot, add_comm]
  rw [h1, hshift, hhead, htail, fwdDiffKernel_eq_zero_of_gt (by omega : (M : ℤ) < (M + 1 : ℕ)),
    add_zero, add_sub_cancel_right, fwdDiffKernel_of_le (by omega : a - 1 ≤ M),
    show M + 1 - a = M - (a - 1) by omega, show M + 1 - 1 = M by omega, mul_comm]

/-- For every `m ∈ [c - N, c - 1]`, the discrete step forward difference has magnitude `≥ 1` and
is nonzero. -/
theorem abs_sum_fwdDiffKernel_step_ge_one (N : ℕ) {c m : ℤ} (hlo : c - (N : ℤ) ≤ m)
    (hhi : m ≤ c - 1) :
    1 ≤ |∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0)| ∧
    ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0) ≠ 0 := by
  let a : ℕ := (c - m).toNat
  have ha1 : 1 ≤ a := by omega
  have haN : a ≤ N := by omega
  have hsum_eq : ∑ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * (if c ≤ m + (j : ℤ) then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc a N, fwdDiffKernel N (j : ℤ) := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc a N) (s₂ := Finset.range (N + 1))
      (fun j hj ↦ Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hj).2)
      (fun j hj hjnot ↦ by
        rw [Finset.mem_range_succ_iff] at hj; rw [Finset.mem_Icc] at hjnot
        rw [ite_eq_right_iff.mpr fun hle ↦ by omega, mul_zero])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hja, _⟩ := Finset.mem_Icc.mp hj
    rw [ite_eq_left_iff.mpr fun hnot ↦ by omega, mul_one]
  rw [hsum_eq, sum_Icc_fwdDiffKernel_eq_choose ha1 haN, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hpos : 1 ≤ ((N - 1).choose (a - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a - 1 ≤ N - 1)
  refine ⟨hpos, fun h0 ↦ ?_⟩
  have habs : |(-1 : ℝ) ^ (N - a) * ((N - 1).choose (a - 1) : ℝ)| = 0 := by rw [h0, abs_zero]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at habs
  linarith

/-- Support `\mathbb{S}_N` of non-vanishing filtered residuals `⟪ε, ψ_{b,m}⟫ ≠ 0` in band `b`. -/
def foldSupport {D : ℕ} [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (T : Fin D → ℝ) (N : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin (D - 1) → ℤ) : Set ℤ :=
  {m : ℤ | seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m) ≠ 0}

theorem foldSupport_def {D : ℕ} [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (T : Fin D → ℝ) (N : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin (D - 1) → ℤ) :
    foldSupport V B lam h T N f b =
      {m : ℤ | seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
        (foldFilter B T N b m) ≠ 0} := by rfl

@[simp] theorem mem_foldSupport_iff {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    {B lam h : ℝ} {T : Fin D → ℝ} {N : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {b : Fin (D - 1) → ℤ} {m : ℤ} :
    m ∈ foldSupport V B lam h T N f b ↔
      seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
        (foldFilter B T N b m) ≠ 0 := by rfl

/-- Upper bound `|⟪γ, ψ_{b,m}⟫| ≤ (T_1 Ω_1 e)^N ‖f‖_∞` (`\label{eq:gamma_bound}`,
`Proofs/FoldDet.tex:11-20`). -/
theorem abs_seqInner_samples_foldFilter_le {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B : ℝ} {T : Fin D → ℝ}
    {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 ≤ T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) (N : ℕ)
    (b : Fin (D - 1) → ℤ) (m : ℤ) :
    |seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m)| ≤
      (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f := by
  rw [seqInner_foldFilter_eq_avg hT hN_B hB N b m]
  have hcard : (bandTailFinset N_B b).card = ∏ j : Fin (D - 1), N_B j := card_bandTailFinset N_B b
  have hpos : (0 : ℝ) < (∏ j : Fin (D - 1), N_B j : ℝ) := mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  rw [one_div, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ kbar ∈ bandTailFinset N_B b,
        |seqInner (fun k₁ : ℤ ↦ f (latticePoint V T (joinIntCoords k₁ kbar)))
          (fun k₁ : ℤ ↦ fwdDiffKernel N (k₁ - m))|
      ≤ ∑ _ ∈ bandTailFinset N_B b, (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f := by
        refine Finset.sum_le_sum fun kbar _ ↦ ?_
        have hslice : (fun k₁ : ℤ ↦ f (latticePoint V T (joinIntCoords k₁ kbar))) =
            fun k₁ : ℤ ↦
              coordSlice V f 0 (joinCoords 0 (tailScaledVec T kbar)) (T 0 * (k₁ : ℝ)) := by
          ext k₁
          rw [latticePoint_joinIntCoords, coordSlice_def, latticePullback_apply]
          congr 2; ext ⟨i, hi⟩
          rcases Nat.eq_zero_or_pos i with rfl | hpos_i
          · simp [joinCoords_apply_zero]
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_i)
            let j' : Fin (D - 1) := ⟨j, by omega⟩
            have hidx : (⟨j + 1, hi⟩ : Fin D) = ⟨j'.1 + 1, by omega⟩ := rfl
            have hne0 : (⟨j'.1 + 1, hi⟩ : Fin D) ≠ 0 := by intro h; simp at h
            rw [hidx, joinCoords_apply_succ, WithLp.ofLp_toLp]; dsimp only
            rw [Function.update_of_ne hne0, joinCoords_apply_succ]
        rw [hslice]
        exact abs_seqInner_coordSlice_fwdDiffKernel_le hV hf hΩ₀ hT₀ N _ m
    _ = (∏ j : Fin (D - 1), N_B j : ℝ) * ((T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_prod]

/-- Exact band-collapsed evaluation of `⟪ε, ψ_{b,m}⟫` along `bandOrigin B b`
(`\label{eq:eps_bound1}`, `Proofs/FoldDet.tex:21-30`). -/
theorem seqInner_residual_foldFilter_eq {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {B : ℝ} (hB_pos : 0 < B) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ}
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (N : ℕ)
    (b : Fin (D - 1) → ℤ) (m : ℤ) :
    seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m) =
      ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
        moduloResidualMD V B lam h f
          (V.toEuclideanLin (joinCoords (((m + (j : ℤ) : ℤ) : ℝ) * T 0) (bandOrigin B b))) := by
  rw [seqInner_foldFilter_eq_avg hT hN_B hB N b m]
  have hpos : (0 : ℝ) < (∏ j : Fin (D - 1), N_B j : ℝ) := mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  have horig : bandOrigin B b ∈ rectBand B b := bandOrigin_mem_rectBand hB_pos b
  have hinner : ∀ kbar ∈ bandTailFinset N_B b,
      seqInner (fun k₁ : ℤ ↦ moduloResidualMD V B lam h f
        (latticePoint V T (joinIntCoords k₁ kbar))) (fun k₁ : ℤ ↦ fwdDiffKernel N (k₁ - m)) =
      ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
        moduloResidualMD V B lam h f
          (V.toEuclideanLin (joinCoords (((m + (j : ℤ) : ℤ) : ℝ) * T 0) (bandOrigin B b))) :=
    fun kbar hkbar ↦ by
      have hmem := (mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b kbar).mp hkbar
      rw [seqInner_fwdDiffKernel_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [latticePoint_joinIntCoords,
        moduloResidualMD_eq_of_mem_rectBand hV hB_pos lam h f hmem horig, mul_comm (T 0),
        mul_comm _ (fwdDiffKernel N (j : ℤ))]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_bandTailFinset, nsmul_eq_mul,
    Nat.cast_prod, one_div, inv_mul_cancel_left₀ hpos.ne']

/-- Lower bound `h ≤ |⟪ε, ψ_{b,m}⟫|` for `m ∈ foldSupport` (`\label{eq:eps_bound2}`,
`Proofs/FoldDet.tex:30-38`). -/
theorem abs_seqInner_residual_foldFilter_ge_of_mem {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {B lam h : ℝ} (hB_pos : 0 < B)
    (hh : 0 ≤ h) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ}
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (N : ℕ) (b : Fin (D - 1) → ℤ) {m : ℤ}
    (hm : m ∈ foldSupport V B lam h T N f b) :
    h ≤ |seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m)| := by
  have heq := seqInner_residual_foldFilter_eq hV hB_pos hT hN_B hB lam h f N b m
  have hex : ∀ j ∈ Finset.range (N + 1), ∃ q : ℤ,
      fwdDiffKernel N (j : ℤ) * moduloResidualMD V B lam h f
        (V.toEuclideanLin (joinCoords (((m + (j : ℤ) : ℤ) : ℝ) * T 0) (bandOrigin B b))) =
        h * (q : ℝ) := fun j hj ↦ by
    obtain ⟨q₀, hq₀⟩ := moduloResidualMD_mem_int_mul_h hV B lam h f
      (((m + (j : ℤ) : ℤ) : ℝ) * T 0) (bandOrigin B b)
    refine ⟨(N.choose j : ℤ) * (-1 : ℤ) ^ (N - j) * q₀, ?_⟩
    rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj), hq₀]; push_cast; ring
  choose q hq using hex
  let K : ℤ := ∑ j ∈ (Finset.range (N + 1)).attach, q j.1 j.2
  have hK : seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m) = h * (K : ℝ) := by
    rw [heq, ← Finset.sum_attach (Finset.range (N + 1))]
    dsimp only [K]; push_cast at hq ⊢; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hq j.1 j.2
  rw [mem_foldSupport_iff, hK] at hm
  rw [hK, abs_mul, abs_of_nonneg hh]
  have hKne : K ≠ 0 := fun hK0 ↦ hm (by simp [hK0])
  exact le_mul_of_one_le_right hh (by exact_mod_cast Int.one_le_abs hKne : (1 : ℝ) ≤ |(K : ℝ)|)

/-- Deterministic noisy threshold detection equivalence (`\label{eq:y_bound1}`,
`\label{eq:y_bound2}`, `Proofs/FoldDet.tex:39-58`): under bounded filtered noise,
`h / 2 ≤ |⟪y, ψ_{b,m}⟫| ↔ m ∈ foldSupport`. -/
theorem abs_seqInner_noisy_foldFilter_ge_iff {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B lam h : ℝ} (hB_pos : 0 < B)
    (hh : 0 ≤ h) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 ≤ T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) (N : ℕ)
    (b : Fin (D - 1) → ℤ) (m : ℤ) {η : (Fin D → ℤ) → ℝ}
    (hnoise : |seqInner η (foldFilter B T N b m)| <
      h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f) :
    h / 2 ≤ |seqInner
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
      (foldFilter B T N b m)| ↔ m ∈ foldSupport V B lam h T N f b := by
  have hsplit : seqInner
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
      (foldFilter B T N b m) =
      seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m) -
      seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
        (foldFilter B T N b m) +
      seqInner η (foldFilter B T N b m) := by
    simp only [seqInner_eq_sum_of_support_subset _ (foldFilter B T N b m)
      (foldFilterSupport N_B N b m)
      (fun k hk ↦ foldFilter_eq_zero_of_notMem_support hT hB N b m hk),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [moduloResidualMD_def]; ring
  have hgam := abs_seqInner_samples_foldFilter_le hV hΩ₀ hT₀ hT hN_B hB hf N b m
  rw [hsplit]
  constructor
  · intro hge; by_contra hnot
    have heps0 : seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
        (foldFilter B T N b m) = 0 := not_not.mp hnot
    rw [heps0, sub_zero] at hge
    have htri := abs_add_le (seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m))
      (seqInner η (foldFilter B T N b m))
    linarith
  · intro hm
    have heps := abs_seqInner_residual_foldFilter_ge_of_mem hV hB_pos hh hT hN_B hB f N b hm
    set gVal := seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m)
    set eVal := seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m)
    set nVal := seqInner η (foldFilter B T N b m)
    have htri1 : |eVal| ≤ |eVal - (gVal + nVal)| + |gVal + nVal| := by
      simpa [sub_add_cancel] using abs_add_le (eVal - (gVal + nVal)) (gVal + nVal)
    have htri2 : |gVal + nVal| ≤ |gVal| + |nVal| := abs_add_le gVal nVal
    have hsym : |eVal - (gVal + nVal)| = |gVal - eVal + nVal| := by
      rw [← abs_neg]; congr 1; ring
    linarith

private theorem seqInner_residual_foldFilter_eq_step_sum {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) (f : EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin (D - 1) → ℤ)
    {m : ℤ} (hm : 0 ≤ m) :
    seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b m) =
      h * ∑ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h f b),
        (foldSignMD V B lam h f b r : ℝ) *
          ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
            (if ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ m + (j : ℤ) then (1 : ℝ) else 0) := by
  rw [seqInner_residual_foldFilter_eq hV hB_pos hT hN_B hB lam h f N b m]
  set R : ℕ := maxFoldCountPos V B lam h f b
  have horig : bandOrigin B b ∈ rectBand B b := bandOrigin_mem_rectBand hB_pos b
  have hterm : ∀ j ∈ Finset.range (N + 1),
      fwdDiffKernel N (j : ℤ) * moduloResidualMD V B lam h f
        (V.toEuclideanLin (joinCoords (((m + (j : ℤ) : ℤ) : ℝ) * T 0) (bandOrigin B b))) =
      fwdDiffKernel N (j : ℤ) * (h * (bandInitConst V B lam h f b : ℝ)) +
        ∑ r ∈ Finset.Icc 1 R, h * (foldSignMD V B lam h f b r : ℝ) *
          (fwdDiffKernel N (j : ℤ) *
            (if ⌈foldTimeMD V B lam h f b r / T 0⌉ ≤ m + (j : ℤ) then (1 : ℝ) else 0)) :=
    fun j _ ↦ by
      rw [moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg hV hB_pos lam h f
          (mul_nonneg (by exact_mod_cast (by omega : 0 ≤ m + (j : ℤ))) hT₀.le) horig,
        partialResidualMD_eq_sum]
      simp_rw [← div_le_iff₀ hT₀, Int.ceil_le]
      rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ ↦ ?_)
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_fwdDiffKernel_eq_zero hN, zero_mul, zero_add, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict separation of integer ceiling fold indices `c_r = ⌈τ_{b,r} / T_1⌉` under
`(N + 1) T_1 Ω_1 ‖f‖_∞ < h` (`Proofs/InputRecClean.tex:12-19`). -/
theorem ceil_foldTimeMD_add_lt_succ {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    {N r : ℕ} (hr : r < maxFoldCountPos V B lam h f b)
    (hsep : ((N : ℝ) + 1) * T₀ * (Ω 0 * supNorm f) < h) :
    ⌈foldTimeMD V B lam h f b r / T₀⌉ + (N : ℤ) + 1 ≤
      ⌈foldTimeMD V B lam h f b (r + 1) / T₀⌉ := by
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf; have h1 :=
      hvar.trans_le (min_le_left _ _); linarith
  have hdt := sub_pos.mpr
    (foldTimeMD_strictMono_le_maxFoldCountPos hV hΩ hB_pos hf hvar b (Nat.lt_succ_self r) hr)
  have hmul := (foldTimeMD_sub_ge_of_lt_maxFoldCountPos hV hΩ hB_pos hf hvar b hr).1
  have hLpos : 0 < Ω 0 * supNorm f := by
    by_contra hle; push Not at hle; have := mul_nonpos_of_nonpos_of_nonneg hle hdt.le; linarith
  have hgap : ((N : ℝ) + 1) * T₀ < foldTimeMD V B lam h f b (r +
    1) - foldTimeMD V B lam h f b r := by
    nlinarith [mul_lt_mul_of_pos_right (lt_of_lt_of_le hsep hmul) (inv_pos.mpr hLpos),
      mul_inv_cancel₀ hLpos.ne']
  have hdiv : foldTimeMD V B lam h f b r / T₀ + ((N : ℝ) + 1) <
      foldTimeMD V B lam h f b (r + 1) / T₀ := by
    rw [lt_div_iff₀ hT₀, add_mul, div_mul_cancel₀ _ hT₀.ne']; linarith
  have hceil1 : (⌈foldTimeMD V B lam h f b r / T₀⌉ : ℝ) <
      foldTimeMD V B lam h f b r / T₀ + 1 := Int.ceil_lt_add_one _
  have hceil2 : foldTimeMD V B lam h f b (r + 1) / T₀ ≤
      (⌈foldTimeMD V B lam h f b (r + 1) / T₀⌉ : ℝ) := Int.le_ceil _
  have hlt : ((⌈foldTimeMD V B lam h f b r / T₀⌉ + (N : ℤ) : ℤ) : ℝ) <
      (⌈foldTimeMD V B lam h f b (r + 1) / T₀⌉ : ℝ) := by push_cast; linarith
  have hltZ := Int.cast_lt.mp hlt; omega

private theorem ceil_foldTimeMD_add_le_of_lt {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    {N i j : ℕ} (hij : i < j) (hj : j ≤ maxFoldCountPos V B lam h f b)
    (hsep : ((N : ℝ) + 1) * T₀ * (Ω 0 * supNorm f) < h) :
    ⌈foldTimeMD V B lam h f b i / T₀⌉ + (N : ℤ) + 1 ≤
      ⌈foldTimeMD V B lam h f b j / T₀⌉ := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjlt : j < maxFoldCountPos V B lam h f b := Nat.lt_of_succ_le hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact (ih hlt hjlt.le).trans
        (by linarith [ceil_foldTimeMD_add_lt_succ hV hΩ hB_pos hT₀ hf hvar b hjlt hsep])
    · exact ceil_foldTimeMD_add_lt_succ hV hΩ hB_pos hT₀ hf hvar b hjlt hsep

/-- Exact characterization of nonnegative fold-support indices `m ≥ 0` as the union of shifted
windows `[⌈τ_{b,r}/T_1⌉ - N, ⌈τ_{b,r}/T_1⌉ - 1]` (`Proofs/InputRecClean.tex:12-27`). -/
theorem mem_foldSupport_iff_of_nonneg_of_sep {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    (hsep : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h) {m : ℤ} (hm : 0 ≤ m) :
    m ∈ foldSupport V B lam h T N f b ↔
      ∃ r ∈ Finset.Icc 1 (maxFoldCountPos V B lam h f b),
        ⌈foldTimeMD V B lam h f b r / T 0⌉ - (N : ℤ) ≤ m ∧
          m ≤ ⌈foldTimeMD V B lam h f b r / T 0⌉ - 1 := by
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := hvar.trans_le (min_le_left _ _); linarith
  set R : ℕ := maxFoldCountPos V B lam h f b
  let c : ℕ → ℤ := fun r ↦ ⌈foldTimeMD V B lam h f b r / T 0⌉
  have hmono_c : ∀ i j, i < j → j ≤ R → c i + (N : ℤ) + 1 ≤ c j :=
    fun _ _ hij hj ↦ ceil_foldTimeMD_add_le_of_lt hV hΩ hB_pos hT₀ hf hvar b hij hj hsep
  rw [mem_foldSupport_iff,
    seqInner_residual_foldFilter_eq_step_sum hV hB_pos hT₀ hT hN_B hB hN f b hm]
  constructor
  · intro hne; by_contra hnot; push Not at hnot
    have hzero : ∑ r ∈ Finset.Icc 1 R, (foldSignMD V B lam h f b r : ℝ) *
        ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
          (if c r ≤ m + (j : ℤ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      by_cases hlo : c r - (N : ℤ) ≤ m
      · rw [sum_fwdDiffKernel_step_of_le hN (by linarith [hnot r hr hlo] : c r ≤ m), mul_zero]
      · rw [sum_fwdDiffKernel_step_of_lt N (by omega : m + (N : ℤ) < c r), mul_zero]
    exact hne (mul_eq_zero_of_right h hzero)
  · rintro ⟨r₀, hr₀, hlo, hhi⟩
    obtain ⟨hr₀1, hr₀R⟩ := Finset.mem_Icc.mp hr₀
    have hsingle : ∑ r ∈ Finset.Icc 1 R, (foldSignMD V B lam h f b r : ℝ) *
        ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
          (if c r ≤ m + (j : ℤ) then (1 : ℝ) else 0) =
        (foldSignMD V B lam h f b r₀ : ℝ) *
          ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
            (if c r₀ ≤ m + (j : ℤ) then (1 : ℝ) else 0) := by
      refine Finset.sum_eq_single r₀ (fun r hr hne ↦ ?_) (fun hnot ↦ absurd hr₀ hnot)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [sum_fwdDiffKernel_step_of_le hN (by linarith [hmono_c r r₀ hlt hr₀R]), mul_zero]
      · rw [sum_fwdDiffKernel_step_of_lt N
          (by linarith [hmono_c r₀ r hgt (Finset.mem_Icc.mp hr).2] : m + (N : ℤ) < c r), mul_zero]
    change h * ∑ r ∈ Finset.Icc 1 R, (foldSignMD V B lam h f b r : ℝ) *
      ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
        (if c r ≤ m + (j : ℤ) then (1 : ℝ) else 0) ≠ 0
    rw [hsingle]
    have hsign := foldSignMD_eq_one_or_neg_one_of_le_maxFoldCountPos hV hΩ hB_pos hf hvar b
      hr₀1 hr₀R
    have hsign_ne : (foldSignMD V B lam h f b r₀ : ℝ) ≠ 0 := by
      rcases hsign with hs | hs <;> simp [hs]
    exact mul_ne_zero hh.ne' (mul_ne_zero hsign_ne (abs_sum_fwdDiffKernel_step_ge_one N hlo hhi).2)

/-- Exact residual pairing at the fold-window start `m = ⌈τ_{b,r} / T_1⌉ - N`
(`Proofs/InputRecClean.tex:44-45`). -/
theorem seqInner_residual_foldFilter_at_foldStart {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB_pos : 0 < B) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    (hsep : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    {r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ maxFoldCountPos V B lam h f b) :
    seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (foldFilter B T N b (⌈foldTimeMD V B lam h f b r / T 0⌉ - (N : ℤ))) =
      h * (foldSignMD V B lam h f b r : ℝ) := by
  set R : ℕ := maxFoldCountPos V B lam h f b
  let c : ℕ → ℤ := fun k ↦ ⌈foldTimeMD V B lam h f b k / T 0⌉
  have hmono_c : ∀ i j, i < j → j ≤ R → c i + (N : ℤ) + 1 ≤ c j :=
    fun _ _ hij hj ↦ ceil_foldTimeMD_add_le_of_lt hV hΩ hB_pos hT₀ hf hvar b hij hj hsep
  have hc0 : c 0 = 0 := by simp [c, foldTimeMD_zero]
  have hm_nonneg : 0 ≤ c r - (N : ℤ) := by have := hmono_c 0 r (by omega) hrR; omega
  rw [seqInner_residual_foldFilter_eq_step_sum hV hB_pos hT₀ hT hN_B hB hN f b hm_nonneg]
  have hsingle : ∑ k ∈ Finset.Icc 1 R, (foldSignMD V B lam h f b k : ℝ) *
      ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
        (if c k ≤ (c r - (N : ℤ)) + (j : ℤ) then (1 : ℝ) else 0) =
      (foldSignMD V B lam h f b r : ℝ) *
        ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
          (if c r ≤ (c r - (N : ℤ)) + (j : ℤ) then (1 : ℝ) else 0) := by
    refine Finset.sum_eq_single r (fun k hk hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, hrR⟩) hnot)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [sum_fwdDiffKernel_step_of_le hN (by linarith [hmono_c k r hlt hrR]), mul_zero]
    · rw [sum_fwdDiffKernel_step_of_lt N
        (by linarith [hmono_c r k hgt (Finset.mem_Icc.mp hk).2] :
          (c r - (N : ℤ)) + (N : ℤ) < c k), mul_zero]
  change h * ∑ k ∈ Finset.Icc 1 R, (foldSignMD V B lam h f b k : ℝ) *
    ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) *
      (if c k ≤ (c r - (N : ℤ)) + (j : ℤ) then (1 : ℝ) else 0) = _
  rw [hsingle, sum_fwdDiffKernel_step_left, mul_one]

/-- The upper ceiling index `⌈τ_{b,r} / T_1⌉` itself lies just outside `foldSupport`
(`Proofs/InputRecClean.tex:4,21,26`). -/
theorem not_mem_foldSupport_at_ceil {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    (hsep : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    {r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ maxFoldCountPos V B lam h f b) :
    ⌈foldTimeMD V B lam h f b r / T 0⌉ ∉ foldSupport V B lam h T N f b := by
  have hc0 : ⌈foldTimeMD V B lam h f b 0 / T 0⌉ = 0 := by simp [foldTimeMD_zero]
  have hm_nonneg : 0 ≤ ⌈foldTimeMD V B lam h f b r / T 0⌉ := by
    have := ceil_foldTimeMD_add_le_of_lt hV hΩ hB_pos hT₀ hf hvar b (by omega : 0 < r) hrR hsep
    omega
  rw [mem_foldSupport_iff_of_nonneg_of_sep hV hΩ hB_pos hT₀ hT hN_B hB hN hf hvar b hsep hm_nonneg]
  rintro ⟨k, hk, hlo, hhi⟩
  obtain ⟨_, hkR⟩ := Finset.mem_Icc.mp hk
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · have := ceil_foldTimeMD_add_le_of_lt hV hΩ hB_pos hT₀ hf hvar b hlt hrR hsep; omega
  · omega
  · have := ceil_foldTimeMD_add_le_of_lt hV hΩ hB_pos hT₀ hf hvar b hgt hkR hsep; omega

/-- Noisy folding-sign recovery at `m = ⌈τ_{b,r} / T_1⌉ - N`:
`-intSign ⟪y, ψ_{b, ⌈τ_{b,r}/T_1⌉ - N}⟫ = s_{b,r}` (`Proofs/InputRecClean.tex:38-54`). -/
theorem intSign_seqInner_noisy_foldFilter_at_foldStart {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB_pos : 0 < B) {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    (hsep : ((N : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h)
    {r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ maxFoldCountPos V B lam h f b)
    {η : (Fin D → ℤ) → ℝ}
    (hnoise : |seqInner η
      (foldFilter B T N b (⌈foldTimeMD V B lam h f b r / T 0⌉ - (N : ℤ)))| <
      h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f) :
    -intSign (seqInner
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
      (foldFilter B T N b (⌈foldTimeMD V B lam h f b r / T 0⌉ - (N : ℤ)))) =
      foldSignMD V B lam h f b r := by
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := hvar.trans_le (min_le_left _ _); linarith
  set m : ℤ := ⌈foldTimeMD V B lam h f b r / T 0⌉ - (N : ℤ)
  have hsplit : seqInner
      (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
      (foldFilter B T N b m) =
      seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m) -
      seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
        (foldFilter B T N b m) +
      seqInner η (foldFilter B T N b m) := by
    simp only [seqInner_eq_sum_of_support_subset _ (foldFilter B T N b m)
      (foldFilterSupport N_B N b m)
      (fun k hk ↦ foldFilter_eq_zero_of_notMem_support hT hB N b m hk),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [moduloResidualMD_def]; ring
  rw [hsplit,
    seqInner_residual_foldFilter_at_foldStart hV hΩ hB_pos hT₀ hT hN_B hB hN hf hvar b hsep hr1 hrR]
  have hgam := abs_seqInner_samples_foldFilter_le hV (hΩ 0) hT₀.le hT hN_B hB hf N b m
  have hpert : |seqInner (fun k ↦ f (latticePoint V T k)) (foldFilter B T N b m) +
      seqInner η (foldFilter B T N b m)| < h / 2 :=
    (abs_add_le _ _).trans_lt (by linarith)
  have hbds := abs_lt.mp hpert
  rcases foldSignMD_eq_one_or_neg_one_of_le_maxFoldCountPos hV hΩ hB_pos hf hvar b hr1 hrR with
    hs | hs
  · rw [hs, Int.cast_one, mul_one, intSign_of_neg (by linarith)]; norm_num
  · rw [hs, Int.cast_neg, Int.cast_one, mul_neg_one, intSign_of_pos (by linarith)]

end FoldSupport

/-! ### 2. Proposition 6 (`\label{prop:fold_det}`) & Variance Counterexample -/

section PropFoldDet

/-- Detection-probability constant `C` in Proposition 6 (`\label{prop:fold_det}`,
`1script.tex:522`) with the exact central binomial factor `2 * (2 * N).choose N`. -/
def foldDetParam {D : ℕ} (h T₁ Ω₁ normF σ B : ℝ) (N : ℕ) (T : Fin D → ℝ) : ℝ :=
  (h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ N * normF) /
    (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
    ∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩)

theorem foldDetParam_def {D : ℕ} (h T₁ Ω₁ normF σ B : ℝ) (N : ℕ) (T : Fin D → ℝ) :
    foldDetParam h T₁ Ω₁ normF σ B N T =
      (h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ N * normF) /
        (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
        ∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) := by rfl

/-- At `N = 1`, `2 * (2 * 1).choose 1 = 2 ^ (1 + 1)`, so `foldDetParam` matches the paper's
denominator verbatim (`1script.tex:522`). -/
theorem foldDetParam_one {D : ℕ} (h T₁ Ω₁ normF σ B : ℝ) (T : Fin D → ℝ) :
    foldDetParam h T₁ Ω₁ normF σ B 1 T =
      (h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ 1 * normF) /
        (σ * Real.sqrt ((2 : ℝ) ^ (1 + 1))) *
        ∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) := by
  rw [foldDetParam_def]; norm_num

/-- **Proposition 6 (`\label{prop:fold_det}`, `1script.tex:510-525`)**:
for i.i.d. `𝒩(0, σ²)` noise `η`, the threshold test `h / 2 ≤ |⟪y, ψ_{b,m}⟫|` correctly decides
`m ∈ foldSupport` with probability strictly exceeding `1 - exp(-C²)`. -/
theorem prop_fold_det {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h σ : ℝ} (hB_pos : 0 < B) (hσ : 0 < σ)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} (hT₀ : 0 < T 0)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hdiff : (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f < h / 2)
    {η : (Fin D → ℤ) → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (b : Fin (D - 1) → ℤ) (m : ℤ) :
    1 - Real.exp (-(foldDetParam h (T 0) (Ω 0) (supNorm f) σ B N T) ^ 2) <
      P.real {ω | h / 2 ≤ |seqInner
        (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k ω)
        (foldFilter B T N b m)| ↔ m ∈ foldSupport V B lam h T N f b} := by
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := (intraBandVar_lt_of_mul_lt hV hΩ hB_pos hf hsuff).trans_le (min_le_left _ _)
    linarith
  set u : ℝ := h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ N * supNorm f
  have hu : 0 < u := sub_pos.mpr hdiff
  let vFilt : ℝ≥0 :=
    (((2 * N).choose N : ℝ≥0) / (totalBandSamples B T : ℝ≥0)) * ⟨σ ^ 2, sq_nonneg σ⟩
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast (by have := two_le_centralBinom hN; omega : 0 < (2 * N).choose N)
  have htot_pos : (0 : ℝ) < (totalBandSamples B T : ℝ) := by
    rw [cast_totalBandSamples_eq_prod_div hT hB]
    exact Finset.prod_pos fun j _ ↦ div_pos hB_pos (hT j)
  have hvFilt_pos : 0 < (vFilt : ℝ) := mul_pos (div_pos hcb_pos htot_pos) (sq_pos_of_pos hσ)
  have hvFilt_ne : vFilt ≠ 0 := NNReal.coe_ne_zero.mp hvFilt_pos.ne'
  have hlaw : HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (foldFilter B T N b m))
      (gaussianReal 0 vFilt) P :=
    hasLaw_seqInner_foldFilter (v := ⟨σ ^ 2, sq_nonneg σ⟩) h_indep hη hT hN_B hB N b m
  have hgauss := measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal hlaw hvFilt_ne hu
  have hsq_eq : (u / (Real.sqrt (vFilt : ℝ) * Real.sqrt 2)) ^ 2 =
      (foldDetParam h (T 0) (Ω 0) (supNorm f) σ B N T) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hvFilt_pos.le, Real.sq_sqrt two_pos.le,
      foldDetParam_def, mul_pow, div_pow, mul_pow σ,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * ((2 * N).choose N : ℝ)), ← Finset.prod_pow]
    have hprod_eq : (∏ j : Fin (D - 1), Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) ^ 2) =
        (totalBandSamples B T : ℝ) := by
      rw [cast_totalBandSamples_eq_prod_div hT hB]
      exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (div_pos hB_pos (hT j)).le
    have hvFilt_val : (vFilt : ℝ) =
        (((2 * N).choose N : ℝ) / (totalBandSamples B T : ℝ)) * σ ^ 2 := rfl
    rw [hprod_eq, hvFilt_val]; dsimp only [u]; field_simp [hcb_pos.ne', htot_pos.ne', hσ.ne']
  rw [hsq_eq] at hgauss
  have hsub : {ω | |seqInner (fun k ↦ η k ω) (foldFilter B T N b m)| < u} ⊆
      {ω | h / 2 ≤ |seqInner
        (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k ω)
        (foldFilter B T N b m)| ↔ m ∈ foldSupport V B lam h T N f b} := fun ω hω ↦
    abs_seqInner_noisy_foldFilter_ge_iff hV (hΩ 0) hB_pos hh.le hT₀.le hT hN_B hB hf N b m hω
  exact lt_of_lt_of_le hgauss (by
    rw [measureReal_def,
      measureReal_def]; exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

end PropFoldDet

/-! ### 3. Proposition 7 (`\label{prop:Mb_det}`) & Parity Counterexample -/

section PropMbDet

/-- Upper bound `|⟪γ, ψ_{b,b*}⟫| ≤ (T_{d*} Ω_{d*} e)^N ‖f‖_∞` (`Proofs/MbDet.tex:5-8`). -/
theorem abs_seqInner_samples_bandFilter_le {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} {jstar : Fin (D - 1)}
    (hΩ_d : 0 ≤ Ω ⟨jstar.1 + 1, by omega⟩) {B : ℝ} {T : Fin D → ℝ}
    {N_B : Fin (D - 1) → ℕ} {b bstar : Fin (D - 1) → ℤ}
    (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hNB_le : N + 1 ≤ N_B jstar)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    |seqInner (fun k ↦ f (latticePoint V T k)) (bandFilter B T N b bstar jstar)| ≤
      (T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ * Real.exp 1) ^ N * supNorm f := by
  rw [seqInner_bandFilter_eq_avg hbstar hb_eq hT hN_B hB hNB_le]
  have hcard : (faceBandFinset N_B b jstar).card = ∏ j ∈ Finset.univ.erase jstar, N_B j :=
    card_faceBandFinset N_B b jstar
  have hpos : (0 : ℝ) < (faceBandSamples B T jstar : ℝ) := by
    rw [faceBandSamples_eq_prod_of_mul jstar hT hB]; exact mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  rw [one_div, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  let dstar : Fin D := ⟨jstar.1 + 1, by omega⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ kface ∈ faceBandFinset N_B b jstar,
        |seqInner
          (fun kd : ℤ ↦ f (latticePoint V T (joinIntCoords 0 (Function.update kface jstar kd))))
          (fun kd : ℤ ↦ fwdDiffKernel N (kd - bandBoundaryShift B T bstar jstar))|
      ≤ ∑ _ ∈ faceBandFinset N_B b jstar,
          (T dstar * Ω dstar * Real.exp 1) ^ N * supNorm f := by
        refine Finset.sum_le_sum fun kface _ ↦ ?_
        let x₀ : EuclideanSpace ℝ (Fin D) :=
          joinCoords 0 (tailScaledVec T (Function.update kface jstar 0))
        have hslice : (fun kd : ℤ ↦
              f (latticePoint V T (joinIntCoords 0 (Function.update kface jstar kd)))) =
            fun kd : ℤ ↦ coordSlice V f dstar x₀ (T dstar * (kd : ℝ)) := by
          ext kd
          rw [latticePoint_joinIntCoords, coordSlice_def, latticePullback_apply]
          congr 2; ext ⟨i, hi⟩
          rcases Nat.eq_zero_or_pos i with rfl | hpos_i
          · have hne_d : (0 : Fin D) ≠ dstar := by
              intro h; have :=
                congrArg Fin.val h; dsimp only [dstar] at this; rw [Fin.val_zero] at this; omega
            rw [show (⟨0, hi⟩ : Fin D) = 0 from rfl, joinCoords_apply_zero, WithLp.ofLp_toLp,
              Function.update_of_ne hne_d, joinCoords_apply_zero]; simp
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_i)
            let j' : Fin (D - 1) := ⟨j, by omega⟩
            have hidx : (⟨j + 1, hi⟩ : Fin D) = ⟨j'.1 + 1, by omega⟩ := rfl
            by_cases hj : j' = jstar
            · have hsame : (⟨j + 1, hi⟩ : Fin D) = dstar := by
                ext; exact congrArg (· + 1) (congrArg Fin.val hj)
              rw [hsame, show dstar = ⟨jstar.1 + 1, by omega⟩ from rfl, joinCoords_apply_succ]
              change (tailScaledVec T (Function.update kface jstar kd)) jstar =
                Function.update x₀.ofLp dstar (T dstar * (kd : ℝ)) dstar
              rw [tailScaledVec_apply, Function.update_self, Function.update_self]
            · have hne_d : (⟨j'.1 + 1, hi⟩ : Fin D) ≠ dstar := by
                intro h; apply hj; ext; simpa [dstar] using congrArg Fin.val h
              rw [hidx, joinCoords_apply_succ, WithLp.ofLp_toLp]
              change tailScaledVec T (Function.update kface jstar kd) j' =
                Function.update x₀.ofLp dstar (T dstar * (kd : ℝ)) ⟨j'.1 + 1, hi⟩
              rw [Function.update_of_ne hne_d, tailScaledVec_apply, Function.update_of_ne hj]
              dsimp only [x₀]; rw [joinCoords_apply_succ, tailScaledVec_apply,
                Function.update_of_ne hj]
        rw [hslice]; exact abs_seqInner_coordSlice_fwdDiffKernel_le hV hf hΩ_d (hT jstar).le N x₀ _
    _ = (faceBandSamples B T jstar : ℝ) * ((T dstar * Ω dstar * Real.exp 1) ^ N * supNorm f) := by
        rw [Finset.sum_const, hcard, faceBandSamples_eq_prod_of_mul jstar hT hB, nsmul_eq_mul,
          Nat.cast_prod]

/-- Exact noiseless inter-band residual pairing
`⟪ε, ψ_{b,b*}⟫ = h (M_{b*} - M_b) (-1)^(N + 1)` (`Proofs/MbDet.tex:44-45`). -/
theorem seqInner_residual_bandFilter_eq {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hNB_le : N + 1 ≤ N_B jstar) (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) :
    seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
      (bandFilter B T N b bstar jstar) =
      h * ((bandInitConst V B lam h f bstar - bandInitConst V B lam h f b : ℤ) : ℝ) *
        (-1 : ℝ) ^ (N + 1) := by
  rw [seqInner_bandFilter_eq_avg hbstar hb_eq hT hN_B hB hNB_le]
  have hpos : (0 : ℝ) < (faceBandSamples B T jstar : ℝ) := by
    rw [faceBandSamples_eq_prod_of_mul jstar hT hB]
    exact mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  have hshift : bandBoundaryShift B T bstar jstar = (N_B jstar : ℤ) * bstar jstar - 1 := by
    rw [bandBoundaryShift_def, bandSampleCount_eq_of_mul (hT jstar) (hB jstar)]
  have h1 : (1 : ℤ) ≤ (N_B jstar : ℤ) := Nat.one_le_cast.mpr (hN_B jstar)
  have hNle : (N : ℤ) + 1 ≤ (N_B jstar : ℤ) := mod_cast hNB_le
  have hinner : ∀ kface ∈ faceBandFinset N_B b jstar,
      seqInner (fun kd : ℤ ↦ moduloResidualMD V B lam h f
        (latticePoint V T (joinIntCoords 0 (Function.update kface jstar kd))))
        (fun kd : ℤ ↦ fwdDiffKernel N (kd - bandBoundaryShift B T bstar jstar)) =
      h * ((bandInitConst V B lam h f bstar - bandInitConst V B lam h f b : ℤ) : ℝ) *
        (-1 : ℝ) ^ (N + 1) := fun kface hkf ↦ by
    obtain ⟨_, hr⟩ := mem_faceBandFinset_iff.mp hkf
    rw [hshift, seqInner_fwdDiffKernel_range]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        moduloResidualMD V B lam h f (latticePoint V T (joinIntCoords 0
          (Function.update kface jstar (((N_B jstar : ℤ) * bstar jstar - 1) + (j : ℤ))))) *
          fwdDiffKernel N (j : ℤ) =
        fwdDiffKernel N (j : ℤ) * (h * (bandInitConst V B lam h f b : ℝ)) +
          fwdDiffKernel N (j : ℤ) * (if j = 0 then (0 : ℝ) else 1) *
            (h * ((bandInitConst V B lam h f bstar - bandInitConst V B lam h f b : ℤ) : ℝ)) :=
      fun j hj ↦ by
        have hjN : j ≤ N := Finset.mem_range_succ_iff.mp hj
        rw [latticePoint_joinIntCoords, Int.cast_zero, mul_zero]
        by_cases hj0 : j = 0
        · subst hj0
          have hmem : tailScaledVec T (Function.update kface jstar
              (((N_B jstar : ℤ) * bstar jstar - 1) + (0 : ℕ))) ∈ rectBand B b := by
            rw [← mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB, mem_bandTailFinset_iff]
            intro i; by_cases hi : i = jstar
            · subst hi; rw [hbstar]; simp only [Function.update_self, Nat.cast_zero, add_zero]
              have hNBi : (1 : ℤ) ≤ (N_B i : ℤ) := Nat.one_le_cast.mpr (hN_B i)
              exact ⟨by nlinarith, by nlinarith⟩
            · simpa [hi] using hr i hi
          rw [moduloResidualMD_zero_eq hV hΩ hB_pos hf hvar hmem]
          simp; ring
        · have hmem : tailScaledVec T (Function.update kface jstar
              (((N_B jstar : ℤ) * bstar jstar - 1) + (j : ℤ))) ∈ rectBand B bstar := by
            rw [← mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB, mem_bandTailFinset_iff]
            intro i; by_cases hi : i = jstar
            · subst hi; simp only [Function.update_self]
              have hlo_i : (N_B i : ℤ) * bstar i ≤
                  (N_B i : ℤ) * bstar i - 1 + (j : ℤ) := by omega
              exact ⟨by linarith, by nlinarith⟩
            · simpa [hi, ← hb_eq i hi] using hr i hi
          rw [moduloResidualMD_zero_eq hV hΩ hB_pos hf hvar hmem,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
          push_cast; ring
    have hsum_step : ∑ j ∈ Finset.range (N + 1),
        fwdDiffKernel N (j : ℤ) * (if j = 0 then (0 : ℝ) else 1) = (-1 : ℝ) ^ (N + 1) := by
      have hzero := sum_fwdDiffKernel_eq_zero hN
      rw [Finset.sum_range_succ', Nat.cast_zero, fwdDiffKernel_zero] at hzero
      rw [Finset.sum_range_succ', Nat.cast_zero,
        ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot, mul_zero, add_zero]
      have h1_j : ∀ j ∈ Finset.range N,
          fwdDiffKernel N ((j + 1 : ℕ) : ℤ) *
            (if j + 1 = 0 then (0 : ℝ) else 1) = fwdDiffKernel N ((j + 1 : ℕ) : ℤ) := fun j _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), mul_one]
      rw [Finset.sum_congr rfl h1_j, pow_succ']
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fwdDiffKernel_eq_zero hN, zero_mul, zero_add, ← Finset.sum_mul, hsum_step]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_faceBandFinset,
    ← faceBandSamples_eq_prod_of_mul jstar hT hB, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hpos.ne']

/-- Inter-band offset increment `𝟙_{|val| ≥ h/2} * sgn(val) * (-1)^N` recovering `M_{b*} - M_b`
(`Proofs/MbDet.tex:21-52`). -/
def bandInitStep (h : ℝ) (N : ℕ) (val : ℝ) : ℤ :=
  if h / 2 ≤ |val| then intSign val * (-1 : ℤ) ^ N else 0

theorem bandInitStep_def (h : ℝ) (N : ℕ) (val : ℝ) :
    bandInitStep h N val = if h / 2 ≤ |val| then intSign val * (-1 : ℤ) ^ N else 0 := by rfl

/-- Helper converting `(N + 1) * T_{j*+1} < B` into `N + 1 ≤ N_B jstar`. -/
theorem nat_succ_le_of_mul_lt_of_eq_mul {B Td : ℝ} {N n : ℕ} (hTd : 0 < Td)
    (hB : B = (n : ℝ) * Td) (hlt : ((N : ℝ) + 1) * Td < B) : N + 1 ≤ n := by
  rw [hB, mul_lt_mul_iff_left₀ hTd] at hlt
  exact_mod_cast hlt.le

/-- Deterministic inter-band initial-constant recovery (`Proofs/MbDet.tex:21-52`):
`M_{b*} = M_b + bandInitStep h N ⟪y, ψ_{b,b*}⟫`. -/
theorem bandInitConst_eq_add_bandInitStep {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hNB_le : N + 1 ≤ N_B jstar) (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    {η : (Fin D → ℤ) → ℝ}
    (hnoise : |seqInner η (bandFilter B T N b bstar jstar)| <
      h / 2 - (T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ * Real.exp 1) ^ N *
        supNorm f) :
    bandInitConst V B lam h f bstar =
      bandInitConst V B lam h f b +
        bandInitStep h N (seqInner
          (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
          (bandFilter B T N b bstar jstar)) := by
  have hvar := intraBandVar_lt_of_mul_lt hV hΩ hB_pos hf hsuff
  have hh : 0 < h := by
    have hnn := intraBandVar_nonneg hV hΩ hB_pos hf
    have h1 := hvar.trans_le (min_le_left _ _)
    linarith
  have hnb : bstar ∈ neighboringBands b := mem_neighboringBands_iff.mpr
    ⟨jstar, by rw [hbstar]; norm_num, hb_eq⟩
  have htriple := bandInitConst_sub_mem_triple hV hΩ hB_pos hh hf hsuff b hnb
  set δM : ℤ := bandInitConst V B lam h f bstar - bandInitConst V B lam h f b
  set val : ℝ := seqInner
    (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
    (bandFilter B T N b bstar jstar)
  have hsplit : val =
      seqInner (fun k ↦ f (latticePoint V T k)) (bandFilter B T N b bstar jstar) +
      h * (δM : ℝ) * (-1 : ℝ) ^ N +
      seqInner η (bandFilter B T N b bstar jstar) := by
    have hsum : val =
        seqInner (fun k ↦ f (latticePoint V T k)) (bandFilter B T N b bstar jstar) -
        seqInner (fun k ↦ moduloResidualMD V B lam h f (latticePoint V T k))
          (bandFilter B T N b bstar jstar) +
        seqInner η (bandFilter B T N b bstar jstar) := by
      dsimp only [val]
      simp only [seqInner_eq_sum_of_support_subset _ (bandFilter B T N b bstar jstar)
        (bandFilterSupport N_B N b bstar jstar)
        (fun k hk ↦ bandFilter_eq_zero_of_notMem_support hb_eq hT hB N hk),
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [moduloResidualMD_def]; ring
    rw [hsum,
      seqInner_residual_bandFilter_eq hV hΩ hB_pos hbstar hb_eq hT hN_B hB hNB_le hN hf hvar,
      pow_succ]
    dsimp only [δM]; ring
  have hgam := abs_seqInner_samples_bandFilter_le hV (hΩ ⟨jstar.1 + 1, by omega⟩) hbstar hb_eq
    hT hN_B hB hNB_le hf
  have hpert : |seqInner (fun k ↦ f (latticePoint V T k)) (bandFilter B T N b bstar jstar) +
      seqInner η (bandFilter B T N b bstar jstar)| < h / 2 :=
    (abs_add_le _ _).trans_lt (by linarith)
  have hbds := abs_lt.mp hpert
  have hstep_eq : bandInitStep h N val = δM := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htriple
    rw [bandInitStep_def]
    rcases htriple with hneg1 | h0 | hpos1
    · rw [hneg1] at hsplit ⊢; push_cast at hsplit
      rcases Nat.even_or_odd N with hev | hodd
      · rw [hev.neg_one_pow] at hsplit ⊢
        have hlt : val < -(h / 2) := by linarith
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith [neg_abs_le val]) hnot,
          intSign_of_neg (by linarith)]
        norm_num
      · rw [hodd.neg_one_pow] at hsplit ⊢
        have hgt : h / 2 < val := by linarith
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hgt.le.trans (le_abs_self val)) hnot,
          intSign_of_pos (by linarith)]
        norm_num
    · rw [h0] at hsplit ⊢; push_cast at hsplit
      have habs : |val| < h / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ite_eq_right_iff.mpr fun hge ↦ absurd hge (not_le.mpr habs)
    · rw [hpos1] at hsplit ⊢; push_cast at hsplit
      rcases Nat.even_or_odd N with hev | hodd
      · rw [hev.neg_one_pow] at hsplit ⊢
        have hgt : h / 2 < val := by linarith
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hgt.le.trans (le_abs_self val)) hnot,
          intSign_of_pos (by linarith)]
        norm_num
      · rw [hodd.neg_one_pow] at hsplit ⊢
        have hlt : val < -(h / 2) := by linarith
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith [neg_abs_le val]) hnot,
          intSign_of_neg (by linarith)]
        norm_num
  dsimp only [δM] at hstep_eq
  omega

/-- General parity discrepancy for odd `N` (`1script.tex:562`): whenever `M_{b*} = M_b + 1`, the
main-text update `M_b + intSign ⟪y, ψ_{b,b*}⟫` yields `M_b - 1 ≠ M_{b*}`. -/
theorem bandInitConst_add_intSign_ne_of_odd {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB_pos : 0 < B)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hNB_le : N + 1 ≤ N_B jstar) (hN : 1 ≤ N) (hodd : Odd N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hstep : bandInitConst V B lam h f bstar = bandInitConst V B lam h f b + 1)
    {η : (Fin D → ℤ) → ℝ}
    (hnoise : |seqInner η (bandFilter B T N b bstar jstar)| <
      h / 2 - (T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ * Real.exp 1) ^ N *
        supNorm f) :
    bandInitConst V B lam h f b +
      intSign (seqInner
        (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
        (bandFilter B T N b bstar jstar)) =
      bandInitConst V B lam h f b - 1 ∧
    bandInitConst V B lam h f b +
      intSign (seqInner
        (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k)
        (bandFilter B T N b bstar jstar)) ≠
      bandInitConst V B lam h f bstar := by
  have hrec := bandInitConst_eq_add_bandInitStep hV hΩ hB_pos hbstar hb_eq hT hN_B hB hNB_le hN
    hf hsuff hnoise
  rw [bandInitStep_def, hodd.neg_one_pow] at hrec; split_ifs at hrec with hge <;> omega

private def sinc2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * Real.sinc (x 0) * Real.sinc (x 1)

private theorem isLatticePaleyWiener_sinc2D :
    IsLatticePaleyWiener (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) sinc2D := by
  let H₁ : ℝ → ℂ := Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (Real.sqrt (Real.pi / 2) : ℂ))
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun ω ↦ 2 * H₁ (ω 0) * H₁ (ω 1)
  have hH₁_int : Integrable H₁ volume := by
    rw [integrable_indicator_iff (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) 1))]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := _)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hH_comp : H = (fun p : ℝ × ℝ ↦ (2 * H₁ p.1) * H₁ p.2) ∘ e := rfl
  have hH_int : Integrable H volume := by
    rw [hH_comp, he_mp.integrable_comp_emb e.measurableEmbedding]
    exact (hH₁_int.const_mul 2).mul_prod hH₁_int
  have hH₁_norm : ∀ t : ℝ, ‖H₁ t‖ ≤ Real.sqrt (Real.pi / 2) := fun t ↦ by
    dsimp only [H₁]; by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact Real.sqrt_nonneg _
  have hH_norm : ∀ ω : EuclideanSpace ℝ (Fin 2), ‖H ω‖ ≤ Real.pi := fun ω ↦ by
    dsimp only [H]; rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    nlinarith [hH₁_norm (ω 0), hH₁_norm (ω 1), norm_nonneg (H₁ (ω 0)), norm_nonneg (H₁ (ω 1))]
  have hH_mem : MemLp H 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hH_int.aestronglyMeasurable]
    refine (hH_int.norm.const_mul Real.pi).mono'
      (hH_int.aestronglyMeasurable.norm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hH_norm ω) (norm_nonneg _)
  have hinv_eq : ∀ x : EuclideanSpace ℝ (Fin 2), bochnerFourierInv H x = (sinc2D x : ℂ) :=
    fun x ↦ by
    rw [bochnerFourierInv_def, show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by
      simp [finrank_euclideanSpace], Nat.cast_ofNat,
      show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Complex.real_smul, Complex.ofReal_inv]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ)⁻¹ =
        (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos, Module.finrank_self, Nat.cast_one,
        show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one, Complex.ofReal_inv]
    have hint_prod : ∫ ω : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) • H ω =
        (∫ u : ℝ, Complex.exp ((u * x 0 : ℝ) * Complex.I) • (2 * H₁ u)) *
          (∫ v : ℝ, Complex.exp ((v * x 1 : ℝ) * Complex.I) • H₁ v) := by
      let g : ℝ × ℝ → ℂ := fun p ↦ (Complex.exp ((p.1 * x 0 : ℝ) * Complex.I) • (2 * H₁ p.1)) *
        (Complex.exp ((p.2 * x 1 : ℝ) * Complex.I) • H₁ p.2)
      have hcongr : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) • H ω) = fun ω ↦ g (e ω) := by
        ext ω; have hinner : ⟪ω, x⟫_ℝ = ω 0 * x 0 + ω 1 * x 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
        have he0 : (e ω).1 = ω 0 := rfl; have he1 : (e ω).2 = ω 1 := rfl
        dsimp only [H, g]; rw [he0, he1, hinner, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          show ((ω 0 * x 0 + ω 1 * x 1 : ℝ) : ℂ) * Complex.I =
            ((ω 0 * x 0 : ℝ) : ℂ) * Complex.I + ((ω 1 * x 1 : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_add]; ring
      rw [hcongr, ← e.measurableEmbedding.integral_map, he_mp.map_eq]
      exact integral_prod_mul (fun u : ℝ ↦ Complex.exp ((u * x 0 : ℝ) * Complex.I) • (2 * H₁ u))
        (fun v : ℝ ↦ Complex.exp ((v * x 1 : ℝ) * Complex.I) • H₁ v)
    have hmul2 : (∫ u : ℝ, Complex.exp ((u * x 0 : ℝ) * Complex.I) • (2 * H₁ u)) =
        2 * ∫ u : ℝ, Complex.exp ((u * x 0 : ℝ) * Complex.I) • H₁ u := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun u ↦ by simp only [smul_eq_mul]; ring)
    have hae_ioo : H₁ =ᵐ[volume]
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (Real.sqrt (Real.pi / 2) : ℂ)) :=
      indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc
    have hs_coord : ∀ t : ℝ,
        (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          ∫ u : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) • H₁ u = (Real.sinc t : ℂ) := fun t ↦ by
      have hcongr_t : ∫ u : ℝ, Complex.exp ((⟪u, t⟫_ℝ : ℂ) * Complex.I) • H₁ u =
          ∫ u : ℝ, Complex.exp ((⟪u, t⟫_ℝ : ℂ) * Complex.I) •
            Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (Real.sqrt (Real.pi / 2) : ℂ)) u :=
        integral_congr_ae (hae_ioo.mono fun u hu ↦ by dsimp only; rw [hu])
      have hspec := bochnerFourierInv_sincSpectrum t
      rw [bochnerFourierInv_apply, Complex.real_smul] at hspec
      have hinner_t : ∀ u : ℝ, ((⟪u, t⟫_ℝ : ℂ) * Complex.I) = ((u * t : ℝ) : ℂ) * Complex.I :=
        fun u ↦ by simp [RCLike.inner_apply, mul_comm]
      simp_rw [hinner_t] at hcongr_t hspec; exact (congrArg _ hcongr_t).trans hspec
    rw [hint_prod, hmul2, h2pi]
    calc _ = 2 * ((((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
            ∫ u : ℝ, Complex.exp ((u * x 0 : ℝ) * Complex.I) • H₁ u) *
            ((((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
            ∫ v : ℝ, Complex.exp ((v * x 1 : ℝ) * Complex.I) • H₁ v) := by ring
      _ = (sinc2D x : ℂ) := by
        rw [hs_coord (x 0), hs_coord (x 1)]; dsimp only [sinc2D]; push_cast; ring
  have hae_sinc : (⇑((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ).symm
      (hH_mem.toLp H)) : _ → ℂ) =ᵐ[volume] fun x ↦ (sinc2D x : ℂ) :=
    (hH_int.coeFn_bochnerPlancherelEquiv_symm_toLp hH_mem).trans (.of_forall hinv_eq)
  have hf_mem : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (sinc2D x : ℂ)) 2 volume :=
    (Lp.memLp ((Lp.bochnerPlancherelEquiv _ ℂ).symm (hH_mem.toLp H))).ae_eq hae_sinc
  have hf_cont : Continuous sinc2D :=
    (continuous_const.mul (Real.continuous_sinc.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).mul
      (Real.continuous_sinc.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  rw [isLatticePaleyWiener_iff]; refine ⟨hf_cont, hf_mem, ?_⟩
  rw [show hf_mem.toLp (fun x ↦ (sinc2D x : ℂ)) =
        (Lp.bochnerPlancherelEquiv _ ℂ).symm (hH_mem.toLp H) from
      Lp.ext (hf_mem.coeFn_toLp.trans hae_sinc.symm),
    (Lp.bochnerPlancherelEquiv _ ℂ).apply_symm_apply]
  filter_upwards [hH_mem.coeFn_toLp] with ω hω hnot; rw [hω]
  have hout : ¬ (|ω 0| < 1 ∧ |ω 1| < 1) := fun hlt ↦ hnot <| by
    rw [mem_latticeSpectralRegion_iff, dualLatticeMatrix_one]
    exact ⟨fun d ↦ ω d, fun d ↦ by fin_cases d; exacts [hlt.1, hlt.2],
      by ext d; fin_cases d <;> simp⟩
  rcases not_and_or.mp hout with h0 | h1
  · have hm : ω 0 ∉ Set.Ioo (-1 : ℝ) 1 := fun hm ↦ h0 (abs_lt.mpr hm); simp [H, H₁, hm]
  · have hm : ω 1 ∉ Set.Ioo (-1 : ℝ) 1 := fun hm ↦ h1 (abs_lt.mpr hm); simp [H, H₁, hm]

private theorem supNorm_sinc2D : supNorm sinc2D = 2 := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2), |sinc2D x| ≤ 2 := fun x ↦ by
    dsimp only [sinc2D]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
    nlinarith [Real.abs_sinc_le_one (x 0), Real.abs_sinc_le_one (x 1),
      abs_nonneg (Real.sinc (x 0)), abs_nonneg (Real.sinc (x 1))]
  have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ |sinc2D x|) :=
    ⟨2, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  exact le_antisymm ((supNorm_le_iff hbdd).mpr hle) (by simpa [sinc2D] using abs_le_supNorm hbdd 0)

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    have h2 := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ by linarith) hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2; linarith
  have heq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]

private theorem sinc2D_hsuff :
    supNorm sinc2D * ((1 / 100 : ℝ) * Real.sqrt (2 : ℝ)) *
      ‖(WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ <
      min ((1 / 2 : ℝ) / 2) (2 * 1 - 3 * (1 / 2)) := by
  have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  rw [supNorm_sinc2D, hnorm]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show 2 * ((1 / 100 : ℝ) * Real.sqrt 2) * Real.sqrt 2 = 1 / 25 by nlinarith]
  exact lt_min (by norm_num) (by norm_num)

/-- Concrete `N = 2` counterexample refuting Proposition 6's `2^N` variance / `√(2^(N+1))`
denominator claim (`1script.tex:522`, `Proofs/FoldDet.tex:78`) under every hypothesis of
Proposition 6 (`1script.tex:510-522`, including `T_2 = 1/200 < B = 1/100`, `N_B = 2`,
`f = 2 sinc(x_1) sinc(x_2) ∈ PW_{I_2, (1, 1)}`, `λ = 1`, `h = 1/2`, `σ = 1/50`): the filtered noise
has exact variance `3 / 2500` (not `2 / 2500`), and the error tail probability strictly exceeds
`exp(-C_paper^2)`. -/
theorem fold_det_two_pow_bound_counterexample {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {η : (Fin 2 → ℤ) → Ω₀ → ℝ}
    (h_indep : iIndepFun η P)
    (hη : ∀ k : Fin 2 → ℤ, HasLaw (η k) (gaussianReal 0 (1 / 2500 : ℝ≥0)) P) :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1; let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℝ := 1 / 100; let lam : ℝ := 1; let h : ℝ := 1 / 2; let σ : ℝ := 1 / 50
    let T : Fin 2 → ℝ := fun d ↦ if d = 0 then 1 / 300 else 1 / 200
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, IsLatticePaleyWiener V Ω f ∧
      intraBandVar V B f < min (h / 2) (2 * lam - 3 * h) ∧
      (T 0 * Ω 0 * Real.exp 1) ^ 2 * supNorm f < h / 2 ∧
      ((2 : ℝ) + 1) * T 0 * (Ω 0 * supNorm f) < h ∧
      0 < T 1 ∧ T 1 < B ∧ B = (2 : ℕ) * T 1 ∧
      HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (foldFilter B T 2 0 0))
        (gaussianReal 0 (3 / 2500 : ℝ≥0)) P ∧
      let A : ℝ := h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ 2 * supNorm f
      let C_paper : ℝ := A / (σ * Real.sqrt ((2 : ℝ) ^ (2 + 1))) * Real.sqrt (B / T 1)
      Real.exp (-(C_paper ^ 2)) <
        P.real {ω | A ≤ |seqInner (fun k ↦ η k ω) (foldFilter B T 2 0 0)|} := by
  intro V Ω B lam h σ T
  have hT : ∀ j : Fin (2 - 1), 0 < T ⟨j.1 + 1, by omega⟩ := fun _ ↦ by norm_num [T]
  have hN_B : ∀ j : Fin (2 - 1), 1 ≤ (fun _ : Fin (2 - 1) ↦ (2 : ℕ)) j := fun _ ↦ by norm_num
  have hB : ∀ j : Fin (2 - 1),
      B = ((fun _ : Fin (2 - 1) ↦ (2 : ℕ)) j : ℝ) * T ⟨j.1 + 1, by omega⟩ :=
    fun _ ↦ by norm_num [B, T]
  have hf := isLatticePaleyWiener_sinc2D; have hexp4 := exp_one_le_four
  have hvar : intraBandVar V B sinc2D < min (h / 2) (2 * lam - 3 * h) :=
    (intraBandVar_le (by simp) (fun _ ↦ zero_le_one) (by norm_num [B]) hf).trans_lt sinc2D_hsuff
  have hdiff : (T 0 * Ω 0 * Real.exp 1) ^ 2 * supNorm sinc2D < h / 2 := by
    rw [supNorm_sinc2D]; simp only [T, Ω, h, ↓reduceIte, mul_one]; nlinarith [Real.exp_pos 1]
  have hlaw0 := hasLaw_seqInner_foldFilter (D := 2) (B := B) (T := T)
    (N_B := fun _ : Fin (2 - 1) ↦ (2 : ℕ)) (v := (1 / 2500 : ℝ≥0)) h_indep hη hT hN_B hB 2 0 0
  have hv_eq : ((((2 * 2).choose 2 : ℝ≥0) /
      (totalBandSamples (D := 2) B T : ℝ≥0)) * (1 / 2500 : ℝ≥0)) = (3 / 2500 : ℝ≥0) := by
    ext; have htot : (totalBandSamples (D := 2) B T : ℝ) = 2 := by
      rw [cast_totalBandSamples_eq_prod_div hT hB]; norm_num [B, T]
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, htot]
    norm_num [show (2 * 2).choose 2 = 6 by decide]
  rw [hv_eq] at hlaw0
  refine ⟨sinc2D, hf, hvar, hdiff, by rw [supNorm_sinc2D]; norm_num [T, Ω, h],
    by norm_num [T], by norm_num [T, B], by norm_num [B, T], hlaw0, ?_⟩
  dsimp only
  set A : ℝ := h / 2 - (T 0 * Ω 0 * Real.exp 1) ^ 2 * supNorm sinc2D
  set C_paper : ℝ := A / (σ * Real.sqrt ((2 : ℝ) ^ (2 + 1))) * Real.sqrt (B / T 1)
  have hA_lo : (1 / 5 : ℝ) < A := by
    dsimp only [A]; rw [supNorm_sinc2D]; simp only [T, Ω, h, ↓reduceIte, mul_one]
    nlinarith [Real.exp_pos 1]
  have hA_hi : A < 1 / 4 := by
    dsimp only [A]; rw [supNorm_sinc2D]; simp only [T, Ω, h, ↓reduceIte, mul_one]
    nlinarith [Real.exp_pos 1]
  have hlo := exp_div_le_measureReal_abs_ge_of_hasLaw_gaussianReal hlaw0
    (by norm_num : (3 / 2500 : ℝ≥0) ≠ 0) (by linarith : 0 < A)
  set s : ℝ := Real.sqrt ((3 / 2500 : ℝ≥0) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 / 2500 := Real.sq_sqrt (by norm_num)
  have hs_gt : (1 / 50 : ℝ) < s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hCp_sq : C_paper ^ 2 = 625 * A ^ 2 := by
    dsimp only [C_paper]
    rw [mul_pow, div_pow, mul_pow, show B / T 1 = 2 by norm_num [B, T],
      show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num [σ]; ring
  have hgap : (7 : ℝ) < C_paper ^ 2 - ((A / s + s / A) ^ 2) / 2 := by
    have hexp : ((A / s + s / A) ^ 2) / 2 = (1250 / 3) * A ^ 2 + 1 + 3 / (5000 * A ^ 2) := by
      have h1 : (A / s + s / A) ^ 2 = A ^ 2 / s ^ 2 + 2 + s ^ 2 / A ^ 2 := by
        field_simp [hs_pos.ne', (show A ≠ 0 by linarith)]; ring
      rw [h1, hs_sq]; field_simp [(show A ≠ 0 by linarith)]; ring
    have hA2 : (1 / 25 : ℝ) < A ^ 2 := by nlinarith
    have hinv : 3 / (5000 * A ^ 2) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [hCp_sq, hexp]; linarith
  have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_le_four])
  have hpref_lt : Real.sqrt (2 * Real.pi) * (A / s) / 2 < 20 := by
    have hdiv : A / s < 25 / 2 := by rw [div_lt_iff₀ hs_pos]; linarith
    nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)]
  have hexp7 : (20 : ℝ) < Real.exp 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hstrict : Real.exp (-(C_paper ^ 2)) <
      (2 / (Real.sqrt (2 * Real.pi) * (A / s))) * Real.exp (-((A / s + s / A) ^ 2) / 2) := by
    rw [show -(C_paper ^ 2) = -((A / s + s / A) ^ 2) / 2 -
        (C_paper ^ 2 - ((A / s + s / A) ^ 2) / 2) by ring,
      Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp (-((A / s + s / A) ^ 2) / 2))]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rw [inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hpref_lt.trans (hexp7.trans (Real.exp_lt_exp.mpr hgap))
  exact hstrict.trans_le hlo

/-- Concrete 2D counterexample (`N = 1`, `V = I_2`, `B = 1/100`, `T = (1/300, 1/300)`, `N_B = 3`,
`λ = 1`, `h = 1/2`, noiseless limit `η = 0` per `1script.tex:588`, `f(x) = 2 sinc(x_1) sinc(x_2)`)
refuting the main-text Proposition 7 update formula without `(-1)^N` (`1script.tex:562`): there
exist adjacent bands `b* = b + 1` satisfying every structural hypothesis of Proposition 7
(including `(N + 1) T_{d*} < B`, `1script.tex:557`) where
`M_b + intSign ⟪y, ψ_{b,b*}⟫ = M_b - 1 ≠ M_{b*}`. -/
theorem mb_det_missing_parity_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (b bstar : Fin 1 → ℤ),
      IsLatticePaleyWiener (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) f ∧
      supNorm f * ((1 / 100 : ℝ) * Real.sqrt (2 : ℝ)) *
        ‖(WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ <
        min ((1 / 2 : ℝ) / 2) (2 * 1 - 3 * (1 / 2)) ∧
      ((1 / 300 : ℝ) * (1 : ℝ) * Real.exp 1) ^ 1 * supNorm f < (1 / 2 : ℝ) / 2 ∧
      ((1 : ℝ) + 1) * (1 / 300 : ℝ) < 1 / 100 ∧ bstar 0 = b 0 + 1 ∧
      bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) f bstar =
        bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) f b + 1 ∧
      bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) f b +
        intSign (seqInner
          (fun k ↦ moduloHysteresisMD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) f
            (latticePoint (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1 / 300) k) + 0)
          (bandFilter (1 / 100) (fun _ ↦ 1 / 300) 1 b bstar 0)) ≠
        bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) f bstar := by
  have hV : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  have hΩ : ∀ d : Fin 2, (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) d := fun _ ↦ zero_le_one
  have hB_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hh_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hf := isLatticePaleyWiener_sinc2D; have hsuff := sinc2D_hsuff
  have hdiff : ((1 / 300 : ℝ) * (1 : ℝ) * Real.exp 1) ^ 1 * supNorm sinc2D < (1 / 2 : ℝ) / 2 := by
    rw [supNorm_sinc2D, pow_one]; linarith [exp_one_le_four]
  let M : ℤ → ℤ := fun k ↦
    bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) sinc2D (fun _ ↦ k)
  let bandImg : ℤ → Set ℝ := fun k ↦
    (fun xbar ↦ firstSlice (1 : Matrix (Fin 2) (Fin 2) ℝ) sinc2D xbar 0) ''
      rectBand (D := 2) (1 / 100) (fun _ : Fin 1 ↦ k)
  have hM0 : 4 ≤ M 0 := by
    have h1 := (bandOscillation_le hV hΩ hB_pos hf (fun _ : Fin 1 ↦ (0 : ℤ)) 0).trans_lt
      (hsuff.trans_le (min_le_left _ _)); rw [bandOscillation_def] at h1
    let orig0 := bandOrigin (D := 2) (1 / 100) (fun _ : Fin 1 ↦ (0 : ℤ))
    have hbdd_hi : BddAbove (bandImg 0) := ⟨2, by
      rintro _ ⟨xbar, _, rfl⟩; dsimp only; rw [firstSlice_def, latticePullback_apply]
      exact (abs_le.mp (by rw [← supNorm_sinc2D]; exact hf.abs_le_supNorm _)).2⟩
    have hval0 : firstSlice (1 : Matrix (Fin 2) (Fin 2) ℝ) sinc2D orig0 0 = 2 := by
      have h0 := joinCoords_apply_zero (D := 2) 0 orig0
      have h1_c : joinCoords (D := 2) 0 orig0 1 = 0 := by
        simpa [orig0] using joinCoords_apply_succ (D := 2) 0 orig0 (0 : Fin (2 - 1))
      simp [firstSlice_def, latticePullback_apply, sinc2D, h0, h1_c]
    have hsup_ge : 2 ≤ sSup (bandImg 0) :=
      hval0 ▸ le_csSup hbdd_hi ⟨orig0, bandOrigin_mem_rectBand (D := 2) hB_pos _, rfl⟩
    change (4 : ℤ) ≤ bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) sinc2D _
    rw [bandInitConst_def]
    exact le_sub_iff_add_le.mpr (by exact_mod_cast Int.le_floor.mpr (by push_cast; linarith))
  let xbarPi : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -Real.pi
  let k₀ : ℤ := bandOfTail (D := 2) (1 / 100) xbarPi 0
  have hk₀_neg : k₀ < 0 := by
    dsimp only [k₀]; rw [bandOfTail_apply]
    exact Int.floor_lt.mpr (by push_cast; linarith [Real.pi_pos])
  have hMk₀ : M k₀ ≤ 1 := by
    have hmem : xbarPi ∈ rectBand (D := 2) (1 / 100) (fun _ : Fin 1 ↦ k₀) := by
      convert mem_rectBand_bandOfTail (D := 2) hB_pos xbarPi using 2; ext j; fin_cases j; rfl
    have hbdd_lo : BddBelow (bandImg k₀) := ⟨-2, by
      rintro _ ⟨xbar, _, rfl⟩; dsimp only; rw [firstSlice_def, latticePullback_apply]
      exact (abs_le.mp (by rw [← supNorm_sinc2D]; exact hf.abs_le_supNorm _)).1⟩
    have hval_pi : firstSlice (1 : Matrix (Fin 2) (Fin 2) ℝ) sinc2D xbarPi 0 = 0 := by
      have h1_c : joinCoords (D := 2) 0 xbarPi 1 = -Real.pi := by
        simpa [xbarPi] using joinCoords_apply_succ (D := 2) 0 xbarPi (0 : Fin (2 - 1))
      have hsin_pi : Real.sinc Real.pi = 0 := by
        rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
      simp [firstSlice_def, latticePullback_apply, sinc2D, h1_c, Real.sinc_neg, hsin_pi]
    have hinf_le : sInf (bandImg k₀) ≤ 0 := csInf_le hbdd_lo ⟨xbarPi, hmem, hval_pi⟩
    change bandInitConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 100) 1 (1 / 2) sinc2D _ ≤ (1 : ℤ)
    rw [bandInitConst_def]
    exact sub_le_iff_le_add.mpr (by
      exact_mod_cast Int.floor_le_iff.mpr (by norm_num; linarith))
  have hex_step : ∃ k : ℤ, M (k + 1) = M k + 1 := by
    by_contra hno; push Not at hno
    have hle_step : ∀ k : ℤ, M (k + 1) ≤ M k := fun k ↦ by
      have hnb : (fun _ : Fin 1 ↦ k + 1) ∈ neighboringBands (D := 2) (fun _ : Fin 1 ↦ k) :=
        mem_neighboringBands_iff.mpr
          ⟨(0 : Fin (2 - 1)), by norm_num, fun j hj ↦ absurd (by ext; omega : j = 0) hj⟩
      have htr := bandInitConst_sub_mem_triple hV hΩ hB_pos hh_pos hf hsuff (fun _ ↦ k) hnb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htr; have hne := hno k
      change M (k + 1) - M k = -1 ∨ M (k + 1) - M k = 0 ∨ M (k + 1) - M k = 1 at htr; omega
    have hdesc : ∀ n : ℕ, M (k₀ + (n : ℤ)) ≤ M k₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact (hle_step _).trans ih
    have := hdesc (-k₀).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k₀), add_neg_cancel] at this; omega
  obtain ⟨k, hk⟩ := hex_step
  have hT : ∀ j : Fin (2 - 1), (0 : ℝ) < (fun _ : Fin 2 ↦ (1 / 300 : ℝ)) ⟨j.1 + 1, by omega⟩ :=
    fun _ ↦ by norm_num
  have hN_B : ∀ j : Fin (2 - 1), 1 ≤ (fun _ : Fin (2 - 1) ↦ (3 : ℕ)) j := fun _ ↦ by norm_num
  have hB : ∀ j : Fin (2 - 1),
      (1 / 100 : ℝ) = ((fun _ : Fin (2 - 1) ↦ (3 : ℕ)) j : ℝ) *
        (fun _ : Fin 2 ↦ (1 / 300 : ℝ)) ⟨j.1 + 1, by omega⟩ := fun _ ↦ by norm_num
  have hnoise : |seqInner (0 : (Fin 2 → ℤ) → ℝ)
      (bandFilter (1 / 100) (fun _ ↦ 1 / 300) 1 (fun _ ↦ k) (fun _ ↦ k + 1) 0)| <
      (1 / 2 : ℝ) / 2 - ((1 / 300 : ℝ) * (1 : ℝ) * Real.exp 1) ^ 1 * supNorm sinc2D := by
    have hz : seqInner (0 : (Fin 2 → ℤ) → ℝ)
        (bandFilter (1 / 100) (fun _ ↦ 1 / 300) 1 (fun _ ↦ k) (fun _ ↦ k + 1) 0) = 0 := by
      simp [seqInner_def]
    rw [hz, abs_zero]; linarith
  have hdisc := (bandInitConst_add_intSign_ne_of_odd hV hΩ hB_pos (jstar := (0 : Fin 1))
    rfl (fun j hj ↦ absurd (by ext; omega : j = 0) hj) hT hN_B hB (N := 1) (by norm_num) le_rfl
    odd_one hf hsuff hk hnoise).2
  exact ⟨sinc2D, fun _ ↦ k, fun _ ↦ k + 1, hf, hsuff, hdiff, by norm_num, rfl, hk, hdisc⟩

/-- Detection-probability constant `C*` in Proposition 7 (`\label{prop:Mb_det}`,
`1script.tex:558`) with the exact central binomial factor `2 * (2 * N).choose N`. -/
def bandDetParam {D : ℕ} (h Tdstar Ωdstar normF σ B : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (jstar : Fin (D - 1)) : ℝ :=
  (h / 2 - (Tdstar * Ωdstar * Real.exp 1) ^ N * normF) /
    (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
    ∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩)

theorem bandDetParam_def {D : ℕ} (h Tdstar Ωdstar normF σ B : ℝ) (N : ℕ) (T : Fin D → ℝ)
    (jstar : Fin (D - 1)) :
    bandDetParam h Tdstar Ωdstar normF σ B N T jstar =
      (h / 2 - (Tdstar * Ωdstar * Real.exp 1) ^ N * normF) /
        (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ))) *
        ∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) := by rfl

/-- **Proposition 7 (`\label{prop:Mb_det}`, `1script.tex:546-570`)**:
for i.i.d. `𝒩(0, σ²)` noise `η`, the inter-band update `M_b + bandInitStep h N ⟪y, ψ_{b,b*}⟫`
recovers `M_{b*}` with probability strictly exceeding `1 - exp(-(C*)²)`. -/
theorem prop_Mb_det {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h σ : ℝ} (hB_pos : 0 < B) (hσ : 0 < σ)
    {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    {N : ℕ} (hNB_le : N + 1 ≤ N_B jstar) (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (hdiff : (T ⟨jstar.1 + 1, by omega⟩ * Ω ⟨jstar.1 + 1, by omega⟩ * Real.exp 1) ^ N *
      supNorm f < h / 2)
    {η : (Fin D → ℤ) → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - Real.exp (-(bandDetParam h (T ⟨jstar.1 + 1, by omega⟩) (Ω ⟨jstar.1 + 1, by omega⟩)
        (supNorm f) σ B N T jstar) ^ 2) <
      P.real {ω | bandInitConst V B lam h f bstar = bandInitConst V B lam h f b +
        bandInitStep h N (seqInner
          (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k ω)
          (bandFilter B T N b bstar jstar))} := by
  set dstar : Fin D := ⟨jstar.1 + 1, by omega⟩
  set u : ℝ := h / 2 - (T dstar * Ω dstar * Real.exp 1) ^ N * supNorm f
  have hu : 0 < u := sub_pos.mpr hdiff
  let vFilt : ℝ≥0 :=
    (((2 * N).choose N : ℝ≥0) / (faceBandSamples B T jstar : ℝ≥0)) * ⟨σ ^ 2, sq_nonneg σ⟩
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast (by have := two_le_centralBinom hN; omega : 0 < (2 * N).choose N)
  have hface_pos : (0 : ℝ) < (faceBandSamples B T jstar : ℝ) := by
    rw [cast_faceBandSamples_eq_prod_div jstar hT hB]
    exact Finset.prod_pos fun j _ ↦ div_pos hB_pos (hT j)
  have hvFilt_pos : 0 < (vFilt : ℝ) := mul_pos (div_pos hcb_pos hface_pos) (sq_pos_of_pos hσ)
  have hvFilt_ne : vFilt ≠ 0 := NNReal.coe_ne_zero.mp hvFilt_pos.ne'
  have hlaw : HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (bandFilter B T N b bstar jstar))
      (gaussianReal 0 vFilt) P :=
    hasLaw_seqInner_bandFilter (v := ⟨σ ^ 2, sq_nonneg σ⟩) h_indep hη hbstar hb_eq
      hT hN_B hB hNB_le
  have hgauss := measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal hlaw hvFilt_ne hu
  have hsq_eq : (u / (Real.sqrt (vFilt : ℝ) * Real.sqrt 2)) ^ 2 =
      (bandDetParam h (T dstar) (Ω dstar) (supNorm f) σ B N T jstar) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hvFilt_pos.le, Real.sq_sqrt two_pos.le,
      bandDetParam_def, mul_pow, div_pow, mul_pow σ,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * ((2 * N).choose N : ℝ)), ← Finset.prod_pow]
    have hprod_eq :
        (∏ j ∈ Finset.univ.erase jstar, Real.sqrt (B / T ⟨j.1 + 1, by omega⟩) ^ 2) =
        (faceBandSamples B T jstar : ℝ) := by
      rw [cast_faceBandSamples_eq_prod_div jstar hT hB]
      exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (div_pos hB_pos (hT j)).le
    have hvFilt_val :
        (vFilt : ℝ) = (((2 * N).choose N : ℝ) / (faceBandSamples B T jstar : ℝ)) * σ ^ 2 := rfl
    rw [hprod_eq, hvFilt_val]; dsimp only [u]
    field_simp [hcb_pos.ne', hface_pos.ne', hσ.ne']
  rw [hsq_eq] at hgauss
  have hsub : {ω | |seqInner (fun k ↦ η k ω) (bandFilter B T N b bstar jstar)| < u} ⊆
      {ω | bandInitConst V B lam h f bstar = bandInitConst V B lam h f b +
        bandInitStep h N (seqInner
          (fun k ↦ moduloHysteresisMD V B lam h f (latticePoint V T k) + η k ω)
          (bandFilter B T N b bstar jstar))} := fun ω hω ↦
    bandInitConst_eq_add_bandInitStep hV hΩ hB_pos hbstar hb_eq hT hN_B hB hNB_le hN hf hsuff hω
  exact lt_of_lt_of_le hgauss (by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

end PropMbDet

/-! ### 4. Section 5.2 Comparison to Line-by-Line USF (`1script.tex:637-658`) -/

section LineByLineUSFComparison

/-- When `N_d^B = 1` along every tail coordinate (`B = T_d` for `d ≥ 2`), `foldFilter` reduces to
the 1D `N`-th order forward difference along line `b` (`1script.tex:640-644`). -/
theorem seqInner_foldFilter_eq_fwdDiff1D_of_one_sample {D : ℕ} [NeZero D] {B : ℝ}
    {T : Fin D → ℝ} (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = T ⟨j.1 + 1, by omega⟩) (N : ℕ)
    (b : Fin (D - 1) → ℤ) (m : ℤ) (y : (Fin D → ℤ) → ℝ) :
    seqInner y (foldFilter B T N b m) =
      seqInner (fun k₁ : ℤ ↦ y (joinIntCoords k₁ b)) (fun k₁ : ℤ ↦ fwdDiffKernel N (k₁ - m)) := by
  have hB1 : ∀ j : Fin (D - 1), B = ((fun _ : Fin (D - 1) ↦ (1 : ℕ)) j : ℝ) *
      T ⟨j.1 + 1, by omega⟩ := fun j ↦ by simp [hB j]
  rw [seqInner_foldFilter_eq_avg hT (fun _ ↦ le_rfl) hB1 N b m]
  have hfin : bandTailFinset (fun _ : Fin (D - 1) ↦ (1 : ℕ)) b = {b} := by
    ext kbar; simp only [mem_bandTailFinset_iff, Nat.cast_one, mul_one, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun j ↦ by have := h j; omega, fun h j ↦ by subst h; omega⟩
  rw [hfin, Finset.sum_singleton]; simp

/-- In line-by-line 1D USF (`N ≥ 1`), the filtered noise standard deviation `σ √((2N choose N))`
is at least `σ √2` (`1script.tex:658`). -/
theorem usf_filtered_noise_std_ge {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) :
    σ * Real.sqrt 2 ≤ σ * Real.sqrt ((2 * N).choose N : ℝ) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast two_le_centralBinom hN)) hσ

/-- For `D ≥ 2` and positive numerator `h/2 - (T_1 Ω_1 e)^N ‖f‖_∞ > 0`, `foldDetParam` diverges
to `+∞` as the per-axis band sample count `n → ∞` (`1script.tex:652-655`). -/
theorem tendsto_foldDetParam_atTop {D : ℕ} (hD : 2 ≤ D) {N : ℕ} {h T₁ Ω₁ normF σ B : ℝ}
    (hσ : 0 < σ) (hnum : 0 < h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ N * normF)
    {Tseq : ℕ → Fin D → ℝ}
    (hTseq : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (D - 1),
      0 < Tseq n ⟨j.1 + 1, by omega⟩ ∧ B = (n : ℝ) * Tseq n ⟨j.1 + 1, by omega⟩) :
    Tendsto (fun n : ℕ ↦ foldDetParam h T₁ Ω₁ normF σ B N (Tseq n)) atTop atTop := by
  let c₀ : ℝ :=
    (h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ N * normF) / (σ * Real.sqrt (2 * ((2 * N).choose N : ℝ)))
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left N two_pos)
  have hc₀ : 0 < c₀ := div_pos hnum (by positivity)
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hprod_ge : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) ≤ ∏ j : Fin (D - 1), Real.sqrt (B / Tseq n ⟨j.1 + 1, by omega⟩) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [Finset.prod_congr rfl fun j _ ↦ show Real.sqrt (B / Tseq n ⟨j.1 + 1, by omega⟩) =
          Real.sqrt (n : ℝ) from by
        obtain ⟨hTj, hBj⟩ := hTseq n hn j; rw [hBj, mul_div_cancel_right₀ _ hTj.ne'],
        Finset.prod_const, Finset.card_fin]
      exact le_self_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
        (by omega : D - 1 ≠ 0)⟩
  simpa [foldDetParam_def, c₀] using
    (tendsto_atTop_mono' atTop hprod_ge hsqrt_atTop).const_mul_atTop hc₀

/-- Asymptotic vanishing of the Proposition 6 error bound `exp(-C²) → 0` as the band sample
count `n → ∞` for `D ≥ 2` (`1script.tex:652-655`). -/
theorem tendsto_fold_det_err_zero {D : ℕ} (hD : 2 ≤ D) {N : ℕ} {h T₁ Ω₁ normF σ B : ℝ}
    (hσ : 0 < σ) (hnum : 0 < h / 2 - (T₁ * Ω₁ * Real.exp 1) ^ N * normF)
    {Tseq : ℕ → Fin D → ℝ}
    (hTseq : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (D - 1),
      0 < Tseq n ⟨j.1 + 1, by omega⟩ ∧ B = (n : ℝ) * Tseq n ⟨j.1 + 1, by omega⟩) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((foldDetParam h T₁ Ω₁ normF σ B N (Tseq n)) ^ 2)))
      atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_foldDetParam_atTop hD hσ hnum hTseq)))
end LineByLineUSFComparison
end Papers.arxiv_2209_06426
