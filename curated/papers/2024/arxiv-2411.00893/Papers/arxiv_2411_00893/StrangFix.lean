module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Blind
   Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels",
   arXiv:2411.00893 (v1), https://arxiv.org/abs/2411.00893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00893.Defs

/-!
# Image Formation, Fourier Decay, and Strang–Fix Moment Decomposition

Formalization of Sections 2 and 3 of `arXiv:2411.00893v1` (Ruiming Guo and Ayush Bhandari,
*Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels*) under
standard Lean axioms.

## Main declarations

* Image formation convolution associativity (`\eqref{eq:ToF measurements}`, `fig:BlkTRI`):
  `irfKernel_apply`, `srfSignal_irfKernel_eq`.
* Fourier decay and Strang–Fix Laplace–Fourier characterization (`\eqref{eq:Strang-Fix conditions}`,
  `\eqref{eq:decay}`, `\eqref{eq:approxSF}`): `fourierSeriesCoeff_deriv_bound`,
  `fourierSeriesCoeff_tendsto_zero`, `laplaceTransform_fourier_eq`,
  `laplaceTransform_fourier_eq_and_bound`, `laplaceTransform_fourier_tendsto_zero`,
  `laplace_fourier_literal_bound_counterexample`, `laplace_fourier_literal_bound_false`,
  `satisfiesStrangFixLaplace_one_iff_fourier`.
* Disproofs and sharp repairs of Lemma 1 (`lemma:moment decomposition`, `\eqref{eq:C formula}`):
  `lemma_moment_decomp_compact_support_false`, `lemma_moment_decomp_wmat_false`,
  `moment_matrix_eq_of_periodic_reprod`, `canonicalMomentMatrix`,
  `canonicalMomentMatrix_mul_eq_one`, `canonicalMomentMatrix_unique_of_eq`,
  `canonicalMomentMatrix_reproduces`, `lemma_moment_decomp_nonunique_of_lt`,
  `strangFix_lemma1_nonvacuous`.

## Source correspondence

* Section 2 (`SBD.tex:228-252`): `irfKernel_apply`, `srfSignal_irfKernel_eq`.
* Section 3 Strang–Fix conditions and Fourier decay (`SBD.tex:287-291, 356-368`):
  `fourierSeriesCoeff_deriv_bound`, `fourierSeriesCoeff_tendsto_zero`,
  `laplaceTransform_fourier_eq`, `laplaceTransform_fourier_eq_and_bound`,
  `laplaceTransform_fourier_tendsto_zero`, `laplace_fourier_literal_bound_counterexample`,
  `laplace_fourier_literal_bound_false`, `satisfiesStrangFixLaplace_one_iff_fourier`.
* Section 3 Lemma 1 (`SBD.tex:372-421`): `lemma_moment_decomp_compact_support_false`,
  `lemma_moment_decomp_wmat_false`, `moment_matrix_eq_of_periodic_reprod`,
  `canonicalMomentMatrix`, `canonicalMomentMatrix_mul_eq_one`,
  `canonicalMomentMatrix_unique_of_eq`, `canonicalMomentMatrix_reproduces`,
  `lemma_moment_decomp_nonunique_of_lt`, `strangFix_lemma1_nonvacuous`.

## Formalization Notes

* `lemma:moment decomposition` (`SBD.tex:372-421`): compact support on `[0, τ)` fails exponential
  reproduction (`lemma_moment_decomp_compact_support_false`); literal `(1/N) diag(φ̂)⁻¹ W_M^N`
  fails both the matrix equation and reproduction (`lemma_moment_decomp_wmat_false`); `μ` is
  non-unique for `M < N` (`lemma_moment_decomp_nonunique_of_lt`), with sharp repairs in
  `moment_matrix_eq_of_periodic_reprod`, `canonicalMomentMatrix`, and its three theorems.
* `SBD.tex:368`: `\mathcal{L}_φ(2π i m / τ) = τ φ̂[m]` (`laplaceTransform_fourier_eq`), so the
  Laplace bound carries `τ^2` (`laplaceTransform_fourier_eq_and_bound`), while the literal
  `τ / |2Mπ| * ‖φ'‖_∞` bound is refuted by `laplace_fourier_literal_bound_counterexample` and
  `laplace_fourier_literal_bound_false`.
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate Matrix Real
open Complex MeasureTheory

/-! ### 1. Image formation convolution associativity -/

/-- Explicit integral formula `irfKernel p ψ t = ∫ t', p t' * ψ (t - t')`. -/
theorem irfKernel_apply (p ψ : ℝ → ℂ) (t : ℝ) :
    irfKernel p ψ t = ∫ t', p t' * ψ (t - t') := by
  rw [irfKernel_def, MeasureTheory.convolution_def]
  simp [ContinuousLinearMap.mul_apply']

/-- Convolution associativity (`\eqref{eq:ToF measurements}`, `fig:BlkTRI`):
`srfSignal Γ τs (irfKernel p ψ) t = ∫ t', (∑ k, Γ k * p (t' - τs k)) * ψ (t - t')`. -/
theorem srfSignal_irfKernel_eq {K : ℕ} (Γ : Fin K → ℂ) (τs : Fin K → ℝ)
    (p ψ : ℝ → ℂ) (t : ℝ)
    (hint : ∀ k : Fin K, Integrable (fun t' ↦ p t' * ψ (t - τs k - t'))) :
    srfSignal Γ τs (irfKernel p ψ) t =
      ∫ t', (∑ k : Fin K, Γ k * p (t' - τs k)) * ψ (t - t') := by
  rw [srfSignal_def]
  have hterm : ∀ k : Fin K,
      Γ k * irfKernel p ψ (t - τs k) = ∫ u, Γ k * p (u - τs k) * ψ (t - u) := by
    intro k; rw [irfKernel_apply]
    have hshift : (∫ t', p t' * ψ (t - τs k - t')) = ∫ u, p (u - τs k) * ψ (t - u) := by
      simp_rw [show ∀ t' : ℝ, p t' * ψ (t - τs k - t') =
        p ((t' + τs k) - τs k) * ψ (t - (t' + τs k)) by intro t'; ring_nf]
      exact integral_add_right_eq_self (fun u ↦ p (u - τs k) * ψ (t - u)) (τs k)
    rw [hshift, ← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
  have hint' : ∀ k : Fin K, Integrable (fun u ↦ Γ k * p (u - τs k) * ψ (t - u)) := fun k ↦ by
    have hshift : Integrable (fun u ↦ p (u - τs k) * ψ (t - u)) := by
      refine ((hint k).comp_sub_right (τs k)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [show t - τs k - (u - τs k) = t - u by ring]
    exact (hshift.const_mul (Γ k)).congr (Filter.Eventually.of_forall fun u ↦ by ring)
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hint' k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Finset.sum_mul]

/-! ### 2. Fourier decay and approximate Strang–Fix conditions -/

private lemma fourier_neg_mul_apply {τ : ℝ} (m : ℤ) (x : ℝ) :
    fourier (T := τ) (-m) (x : AddCircle τ) =
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)) := by
  rw [fourier_coe_apply]; congr 1; push_cast; ring

private lemma fourierSeriesCoeff_eq_integral {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (m : ℤ) :
    fourierSeriesCoeff hτ φ m = (τ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..τ,
        φ x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)) := by
  rw [fourierSeriesCoeff_def, fourierCoeffOn_eq_integral, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, sub_zero, one_div]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
  rw [smul_eq_mul, mul_comm, fourier_coe_apply]
  congr 2; push_cast; ring

/-- Fourier coefficient decay bound `\eqref{eq:decay}` via integration by parts on `[0, τ]`. -/
theorem fourierSeriesCoeff_deriv_bound {τ : ℝ} (hτ : 0 < τ) (φ φ' : ℝ → ℂ) (B : ℝ)
    (hderiv : ∀ x ∈ Set.Icc 0 τ, HasDerivAt φ (φ' x) x)
    (hint : IntervalIntegrable φ' volume 0 τ)
    (hper : φ 0 = φ τ) (hbound : ∀ x ∈ Set.Icc 0 τ, ‖φ' x‖ ≤ B)
    (m : ℤ) (hm : m ≠ 0) :
    ‖fourierSeriesCoeff hτ φ m‖ ≤ τ / (2 * |(m : ℝ)| * Real.pi) * B := by
  rw [fourierSeriesCoeff_def]
  have hderiv' : ∀ x ∈ Set.uIcc 0 τ, HasDerivAt φ (φ' x) x := by rwa [Set.uIcc_of_le hτ.le]
  rw [fourierCoeffOn_of_hasDerivAt hτ hm hderiv' hint, hper, sub_self, mul_zero, zero_sub,
    Complex.ofReal_zero, sub_zero]
  have hnorm_coeff : ‖fourierCoeffOn hτ φ' m‖ ≤ B := by
    rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hτ)]
    have hint_le : ‖∫ x in (0 : ℝ)..τ,
        fourier (T := τ - 0) (-m) (x : AddCircle (τ - 0)) • φ' x‖ ≤ B * |τ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le hτ.le] at hx
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hbound x (Set.Ioc_subset_Icc_self hx)
    have hle := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / τ)
    rw [sub_zero, abs_of_pos hτ] at hle
    exact hle.trans_eq (by field_simp [hτ.ne'])
  have hfac :
      ‖1 / (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * -((τ : ℂ) * fourierCoeffOn hτ φ' m)‖ =
        (τ / (2 * |(m : ℝ)| * Real.pi)) * ‖fourierCoeffOn hτ φ' m‖ := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      Complex.norm_intCast]
    ring
  rw [hfac]
  gcongr

/-- Asymptotic decay of Fourier coefficients (`\eqref{eq:approxSF}`): for every `ε > 0`, all
modes with `|m| > M` satisfy `‖fourierSeriesCoeff hτ φ m‖ < ε`. -/
theorem fourierSeriesCoeff_tendsto_zero {τ : ℝ} (hτ : 0 < τ) (φ φ' : ℝ → ℂ) (B : ℝ)
    (hderiv : ∀ x ∈ Set.Icc 0 τ, HasDerivAt φ (φ' x) x)
    (hint : IntervalIntegrable φ' volume 0 τ)
    (hper : φ 0 = φ τ) (hbound : ∀ x ∈ Set.Icc 0 τ, ‖φ' x‖ ≤ B) :
    ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
      ∀ m : ℤ, (M : ℤ) < |m| → ‖fourierSeriesCoeff hτ φ m‖ < ε := by
  intro ε hε
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hbound 0 ⟨le_rfl, hτ.le⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (τ * B / (2 * Real.pi * ε))
  refine ⟨N₀ + 1, Nat.succ_pos N₀, fun m hm ↦ ?_⟩
  have hm_ne : m ≠ 0 := abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hm)
  have hm_gt : (N₀ + 1 : ℝ) < |(m : ℝ)| := by
    have hlt : ((N₀ + 1 : ℕ) : ℝ) < ((|m| : ℤ) : ℝ) := by exact_mod_cast hm
    simpa [Int.cast_abs] using hlt
  have hden_pos : 0 < 2 * |(m : ℝ)| * Real.pi := by
    have hm_abs : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
    positivity
  have h2 : τ * B < |(m : ℝ)| * (2 * Real.pi * ε) :=
    (div_lt_iff₀ (by positivity)).mp (lt_trans (by linarith) hm_gt)
  have hlt_eps : τ / (2 * |(m : ℝ)| * Real.pi) * B < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    exact h2.trans_eq (by ring)
  exact lt_of_le_of_lt
    (fourierSeriesCoeff_deriv_bound hτ φ φ' B hderiv hint hper hbound m hm_ne) hlt_eps

/-- Exact link between `laplaceTransform` at `2π i m / τ` and `fourierSeriesCoeff hτ φ m` when
`φ` is supported in `Set.Icc 0 τ`. -/
theorem laplaceTransform_fourier_eq {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ)
    (hsupp : ∀ t ∉ Set.Icc 0 τ, φ t = 0) (m : ℤ) :
    laplaceTransform φ (2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ)) =
      (τ : ℂ) * fourierSeriesCoeff hτ φ m := by
  rw [laplaceTransform_def, fourierSeriesCoeff_eq_integral]
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hτC, one_mul, intervalIntegral.integral_of_le hτ.le]
  let F : ℝ → ℂ := fun t ↦
    φ t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ)) * (t : ℂ))
  have hcongr :
      ∫ t in Set.Ici (0 : ℝ), F t = ∫ t in Set.Ici (0 : ℝ), (Set.Ioc 0 τ).indicator F t := by
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ici ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
    filter_upwards [hne0] with t ht0 ht_mem
    by_cases ht_ioc : t ∈ Set.Ioc 0 τ
    · rw [Set.indicator_of_mem ht_ioc]
    · rw [Set.indicator_of_notMem ht_ioc]
      have ht_gt : τ < t := by
        by_contra hle; exact ht_ioc ⟨lt_of_le_of_ne ht_mem (Ne.symm ht0), not_lt.mp hle⟩
      simp [F, hsupp t (fun h ↦ not_lt_of_ge h.2 ht_gt)]
  have hinter : Set.Ici (0 : ℝ) ∩ Set.Ioc 0 τ = Set.Ioc 0 τ :=
    Set.inter_eq_right.mpr fun _ hx ↦ hx.1.le
  rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  dsimp only [F]; congr 2; ring

/-- Laplace-Fourier link and `τ ^ 2` decay bound at `2π i m / τ` (`SBD.tex:368`, restoring the
factor of `τ` omitted in prose). -/
theorem laplaceTransform_fourier_eq_and_bound {τ : ℝ} (hτ : 0 < τ) (φ φ' : ℝ → ℂ) (B : ℝ)
    (hsupp : ∀ t ∉ Set.Icc 0 τ, φ t = 0)
    (hderiv : ∀ x ∈ Set.Icc 0 τ, HasDerivAt φ (φ' x) x)
    (hint : IntervalIntegrable φ' volume 0 τ)
    (hper : φ 0 = φ τ) (hbound : ∀ x ∈ Set.Icc 0 τ, ‖φ' x‖ ≤ B)
    (m : ℤ) (hm : m ≠ 0) :
    laplaceTransform φ (2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ)) =
        (τ : ℂ) * fourierSeriesCoeff hτ φ m ∧
      ‖laplaceTransform φ (2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ))‖ ≤
        τ ^ 2 / (2 * |(m : ℝ)| * Real.pi) * B := by
  have heq := laplaceTransform_fourier_eq hτ φ hsupp m
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have hbd := fourierSeriesCoeff_deriv_bound hτ φ φ' B hderiv hint hper hbound m hm
  calc
    τ * ‖fourierSeriesCoeff hτ φ m‖ ≤ τ * (τ / (2 * |(m : ℝ)| * Real.pi) * B) := by gcongr
    _ = τ ^ 2 / (2 * |(m : ℝ)| * Real.pi) * B := by ring

/-- Asymptotic vanishing of `laplaceTransform` at the Fourier frequencies `2π i m / τ`
(`SBD.tex:368`), derived from `fourierSeriesCoeff_tendsto_zero` and
`laplaceTransform_fourier_eq`. -/
theorem laplaceTransform_fourier_tendsto_zero {τ : ℝ} (hτ : 0 < τ) (φ φ' : ℝ → ℂ) (B : ℝ)
    (hsupp : ∀ t ∉ Set.Icc 0 τ, φ t = 0)
    (hderiv : ∀ x ∈ Set.Icc 0 τ, HasDerivAt φ (φ' x) x)
    (hint : IntervalIntegrable φ' volume 0 τ)
    (hper : φ 0 = φ τ) (hbound : ∀ x ∈ Set.Icc 0 τ, ‖φ' x‖ ≤ B) :
    ∀ ε > 0, ∃ M : ℕ, 0 < M ∧ ∀ m : ℤ, (M : ℤ) < |m| →
      ‖laplaceTransform φ (2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ))‖ < ε := by
  intro ε hε
  obtain ⟨M, hM, hlt⟩ :=
    fourierSeriesCoeff_tendsto_zero hτ φ φ' B hderiv hint hper hbound (ε / τ) (div_pos hε hτ)
  refine ⟨M, hM, fun m hm ↦ ?_⟩
  rw [laplaceTransform_fourier_eq hτ φ hsupp m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hτ]
  exact (mul_lt_mul_of_pos_left (hlt m hm) hτ).trans_eq (mul_div_cancel₀ ε hτ.ne')

/-- Characterization of the `H = 1` generalized Strang–Fix Laplace condition
`\eqref{eq:Strang-Fix conditions}` (`SBD.tex:287-291`) in terms of `fourierSeriesCoeff` when `φ`
is supported in `Set.Icc 0 τ`, `τ = N * T`, and `ν m = 2π i m / τ`. -/
theorem satisfiesStrangFixLaplace_one_iff_fourier {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) (hτ_eq : τ = (N : ℝ) * T)
    (φ : ℝ → ℂ) (hsupp : ∀ t ∉ Set.Icc 0 τ, φ t = 0)
    (ν : Fin M → ℂ)
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (τ : ℂ)) :
    SatisfiesStrangFixLaplace φ T 1 ν ↔
      ∀ m : Fin M, fourierSeriesCoeff hτ φ m.val ≠ 0 ∧
        ∀ l : ℤ, l ≠ 0 → fourierSeriesCoeff hτ φ ((m.val : ℤ) + l * (N : ℤ)) = 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hshift : ∀ (m : Fin M) (l : ℤ),
      ν m + 2 * Real.pi * Complex.I * (l : ℂ) / (T : ℂ) =
        2 * Real.pi * Complex.I * (((m.val : ℤ) + l * (N : ℤ) : ℤ) : ℂ) / (τ : ℂ) := by
    intro m l; rw [hν m, hτ_eq]; push_cast; field_simp [hNC, hTC]
  rw [satisfiesStrangFixLaplace_iff]
  constructor
  · intro H m
    obtain ⟨hne, hzero⟩ := H m 0
    simp only [Fin.val_zero, iteratedDeriv_zero] at hne hzero
    rw [hν m, show (m.val : ℂ) = ((m.val : ℤ) : ℂ) by norm_cast,
      laplaceTransform_fourier_eq hτ φ hsupp (m.val : ℤ), mul_ne_zero_iff] at hne
    refine ⟨hne.2, fun l hl ↦ ?_⟩
    have hl0 := hzero l hl
    rw [hshift m l, laplaceTransform_fourier_eq hτ φ hsupp ((m.val : ℤ) + l * (N : ℤ)),
      mul_eq_zero] at hl0
    exact hl0.resolve_left hτC
  · intro H m h
    rw [Fin.eq_zero h, Fin.val_zero, iteratedDeriv_zero]
    obtain ⟨hne, hzero⟩ := H m
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [hν m, show (m.val : ℂ) = ((m.val : ℤ) : ℂ) by norm_cast,
        laplaceTransform_fourier_eq hτ φ hsupp (m.val : ℤ)]
      exact mul_ne_zero hτC hne
    · rw [hshift m l, laplaceTransform_fourier_eq hτ φ hsupp ((m.val : ℤ) + l * (N : ℤ)),
        hzero l hl, mul_zero]

/-! ### 3. Root-of-unity helpers and Lemma 1 disproofs -/

private lemma xi_add (N : ℕ) (a b : ℤ) : xi N (a + b) = xi N a * xi N b := by
  rw [xi_def, xi_def, xi_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma xi_mul_nat (N : ℕ) (n : ℕ) (k : ℤ) : xi N ((n : ℤ) * k) = (xi N k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, xi_add, ih, pow_succ]

private lemma xi_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℤ) : xi N k = 1 ↔ (N : ℤ) ∣ k := by
  rw [xi_def, Complex.exp_eq_one_iff]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨r, hr⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (k : ℂ) / (N : ℂ) = (r : ℂ) := mul_left_cancel₀ hpi (by
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) := by ring
        _ = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hr
        _ = 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) := by ring)
    have hk : (k : ℂ) = ((r * (N : ℤ) : ℤ) : ℂ) := by
      push_cast; exact (div_eq_iff hNC).mp h1
    exact ⟨r, by rw [Int.cast_injective hk, mul_comm]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    push_cast; field_simp [hNC]

private lemma sum_xi_mul_eq_ite {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ n : Fin N, xi N ((n.val : ℤ) * k) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  simp_rw [xi_mul_nat]
  by_cases hdvd : (N : ℤ) ∣ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]; simp [(xi_eq_one_iff hN k).mpr hdvd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
    have hne1 : xi N k ≠ 1 := fun h ↦ hdvd ((xi_eq_one_iff hN k).mp h)
    have hpow : (xi N k) ^ N = 1 := by
      rw [← xi_mul_nat]; exact (xi_eq_one_iff hN _).mpr ⟨k, rfl⟩
    have hgeom := geom_sum_mul (xi N k) N
    rw [hpow, sub_self] at hgeom
    have hsum0 : ∑ i ∈ Finset.range N, (xi N k) ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    rw [← Fin.sum_univ_eq_sum_range] at hsum0
    exact hsum0

private lemma sum_xi_diff_eq_ite {N : ℕ} (hN : 0 < N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ n : Fin N, xi N ((n.val : ℤ) * ((a : ℤ) - (b : ℤ))) = if a = b then (N : ℂ) else 0 := by
  rw [sum_xi_mul_eq_ite hN ((a : ℤ) - (b : ℤ))]
  have hdvd_iff : (N : ℤ) ∣ ((a : ℤ) - (b : ℤ)) ↔ a = b := by
    refine ⟨?_, fun h ↦ by subst h; simp⟩
    rintro ⟨r, hr⟩
    have hr0 : r = 0 := by nlinarith
    subst hr0; omega
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd_iff.mp h) hab),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]

private lemma fourierSeriesCoeff_fourier_exp {τ : ℝ} (hτ : 0 < τ) (k m : ℤ) :
    fourierSeriesCoeff hτ
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))) m =
      if m = k then 1 else 0 := by
  have : Fact (0 < τ) := ⟨hτ⟩
  rw [fourierSeriesCoeff_def]
  have hfun :
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))) =
        fun t : ℝ ↦ fourier (T := τ) k (t : AddCircle τ) := by
    ext t; exact (fourier_coe_apply (T := τ) (n := k) (x := t)).symm
  have heq :
      fourierCoeffOn hτ (fun t : ℝ ↦ fourier (T := τ) k (t : AddCircle τ)) m =
        fourierCoeff (T := τ) (fourier k) m := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0, sub_zero, zero_add]
  rw [hfun, heq, fourierCoeff_fourier, Pi.single_apply, eq_comm]

private lemma fourierSeriesCoeff_add {τ : ℝ} (hτ : 0 < τ) {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 τ) (hg : IntervalIntegrable g volume 0 τ) (m : ℤ) :
    fourierSeriesCoeff hτ (fun t ↦ f t + g t) m =
      fourierSeriesCoeff hτ f m + fourierSeriesCoeff hτ g m := by
  simp_rw [fourierSeriesCoeff_eq_integral]
  rw [← mul_add]
  congr 1
  have hfm : IntervalIntegrable
      (fun x ↦ f x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)))
      volume 0 τ := hf.mul_continuousOn (by fun_prop)
  have hgm : IntervalIntegrable
      (fun x ↦ g x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)))
      volume 0 τ := hg.mul_continuousOn (by fun_prop)
  rw [show (fun x ↦
      (f x + g x) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ))) =
      fun x ↦ f x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)) +
        g x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)) by ext x; ring,
    intervalIntegral.integral_add hfm hgm]

private lemma ofReal_cos_eq_half_exp (θ : ℝ) :
    (Real.cos θ : ℂ) = (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
  have hp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show (-(θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hp, hm]; ring

private lemma fourierSeriesCoeff_const_mul {τ : ℝ} (hτ : 0 < τ) (c : ℂ) (f : ℝ → ℂ) (m : ℤ) :
    fourierSeriesCoeff hτ (fun t ↦ c * f t) m = c * fourierSeriesCoeff hτ f m := by
  simp_rw [fourierSeriesCoeff_eq_integral]
  rw [show (fun x : ℝ ↦
      c * f x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ))) =
      fun x : ℝ ↦ c *
        (f x * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (τ : ℂ)))
      by ext x; ring, intervalIntegral.integral_const_mul]
  ring

private lemma fourierSeriesCoeff_congr_Icc {τ : ℝ} (hτ : 0 < τ) {f g : ℝ → ℂ}
    (h : ∀ x ∈ Set.Icc 0 τ, f x = g x) (m : ℤ) :
    fourierSeriesCoeff hτ f m = fourierSeriesCoeff hτ g m := by
  simp_rw [fourierSeriesCoeff_eq_integral]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hτ.le] at hx
  rw [h x hx]

private noncomputable def err2PhiReal (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 8 then 1 - Real.cos (Real.pi * t / 2)
  else 0

private noncomputable def err2PhiDerivReal (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 8 then (Real.pi / 2) * Real.sin (Real.pi * t / 2)
  else 0

private noncomputable def err2Phi (t : ℝ) : ℂ := (err2PhiReal t : ℂ)

private noncomputable def err2PhiDeriv (t : ℝ) : ℂ := (err2PhiDerivReal t : ℂ)

private lemma continuous_err2PhiDerivReal : Continuous err2PhiDerivReal := by
  have hc8 : Continuous fun t : ℝ ↦
      if t ≤ 8 then (Real.pi / 2) * Real.sin (Real.pi * t / 2) else 0 := by
    refine Continuous.if_le ?_ continuous_zero continuous_id continuous_const fun t ht ↦ ?_
    · exact continuous_const.mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))
    · rw [ht, show Real.pi * 8 / 2 = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.sin_int_mul_pi,
        mul_zero]
  refine Continuous.if_le continuous_zero hc8 continuous_id continuous_const fun t ht ↦ ?_
  rw [ht, ite_eq_left_iff.mpr (by intro h; exfalso; norm_num at h), mul_zero, zero_div,
    Real.sin_zero, mul_zero]

private lemma hasDerivAt_err2PhiReal (x : ℝ) :
    HasDerivAt err2PhiReal (err2PhiDerivReal x) x := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.cos (Real.pi * t / 2)
  have hf : ∀ t : ℝ, HasDerivAt f ((Real.pi / 2) * Real.sin (Real.pi * t / 2)) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    have hd := (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * t / 2)).comp t ha)
    exact hd.congr_deriv (by ring)
  have eq0 : ∀ t ∈ Set.Iic (0 : ℝ), err2PhiReal t = 0 := fun t ht ↦ by
    simp only [err2PhiReal, Set.mem_Iic.mp ht, ↓reduceIte]
  have eq1 : ∀ t ∈ Set.Icc (0 : ℝ) 8, err2PhiReal t = f t := fun t ⟨ht0, ht8⟩ ↦ by
    dsimp only [err2PhiReal, f]
    rcases eq_or_lt_of_le ht0 with rfl | h0
    · simp
    · split_ifs <;> linarith
  have eq2 : ∀ t ∈ Set.Ici (8 : ℝ), err2PhiReal t = 0 := fun t ht ↦ by
    dsimp only [err2PhiReal]
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | h8
    · split_ifs; all_goals try linarith
      rw [show Real.pi * 8 / 2 = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.cos_int_mul_pi]
      norm_num
    · split_ifs <;> linarith
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [show err2PhiDerivReal x = 0 by simp [err2PhiDerivReal, hx0.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun t ht ↦ eq0 t ht.le)
  · rw [show err2PhiDerivReal 0 = 0 by simp [err2PhiDerivReal]]
    have hL : HasDerivWithinAt err2PhiReal 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr eq0 (eq0 0 le_rfl)
    have hR : HasDerivWithinAt err2PhiReal 0 (Set.Icc 0 8) 0 :=
      ((hf 0).hasDerivWithinAt.congr_deriv (by
        rw [mul_zero, zero_div, Real.sin_zero, mul_zero])).congr
          eq1 (eq1 0 ⟨le_rfl, by norm_num⟩)
    have hU := hL.union hR
    rw [show Set.Iic (0 : ℝ) ∪ Set.Icc 0 8 = Set.Iic 8 by
      ext y; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]; constructor <;> intro h
      · rcases h with hy | ⟨_, hy⟩ <;> linarith
      · exact (le_total y 0).imp id fun hy ↦ ⟨hy, h⟩] at hU
    exact hU.hasDerivAt (Iic_mem_nhds (by norm_num : (0 : ℝ) < 8))
  · rcases lt_trichotomy x 8 with hx8 | rfl | hx8
    · rw [show err2PhiDerivReal x = (Real.pi / 2) * Real.sin (Real.pi * x / 2) by
        simp [err2PhiDerivReal, not_le.mpr hx0, hx8.le]]
      exact (hf x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx8) fun t ht ↦ eq1 t ⟨ht.1.le, ht.2.le⟩)
    · rw [show err2PhiDerivReal 8 = 0 by
        dsimp only [err2PhiDerivReal]; split_ifs; all_goals try linarith
        rw [show Real.pi * 8 / 2 = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.sin_int_mul_pi,
          mul_zero]]
      have hL : HasDerivWithinAt err2PhiReal 0 (Set.Icc 0 8) 8 :=
        ((hf 8).hasDerivWithinAt.congr_deriv (by
          rw [show Real.pi * 8 / 2 = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.sin_int_mul_pi,
            mul_zero])).congr eq1 (eq1 8 ⟨by norm_num, le_rfl⟩)
      have hR : HasDerivWithinAt err2PhiReal 0 (Set.Ici 8) 8 :=
        (hasDerivAt_const (8 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr eq2 (eq2 8 le_rfl)
      have hU := hL.union hR
      rw [show Set.Icc (0 : ℝ) 8 ∪ Set.Ici 8 = Set.Ici 0 by
        ext y; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]; constructor <;> intro h
        · rcases h with ⟨h0, _⟩ | h8 <;> linarith
        · rcases le_total y 8 with hy | hy
          · exact Or.inl ⟨h, hy⟩
          · exact Or.inr hy] at hU
      exact hU.hasDerivAt (Ici_mem_nhds (by norm_num : (0 : ℝ) < 8))
    · rw [show err2PhiDerivReal x = 0 by
        simp [err2PhiDerivReal, not_le.mpr hx0, not_le.mpr hx8]]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx8) fun t ht ↦ eq2 t ht.le)

private lemma err2Phi_spec (h8 : (0 : ℝ) < 8) :
    (∀ t ∉ Set.Ico (0 : ℝ) 8, err2Phi t = 0) ∧
      (∀ t : ℝ, (err2Phi t).im = 0) ∧
      ContDiff ℝ 1 err2Phi ∧
      (∀ x : ℝ, HasDerivAt err2Phi (err2PhiDeriv x) x) ∧
      IntervalIntegrable err2PhiDeriv volume 0 8 ∧
      err2Phi 0 = err2Phi 8 ∧
      (∀ x : ℝ, ‖err2PhiDeriv x‖ ≤ Real.pi / 2) ∧
      (8 : ℝ) / (2 * (1 : ℝ) * Real.pi) * (Real.pi / 2) <
        ‖laplaceTransform err2Phi (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / (8 : ℂ))‖ := by
  have hsupp : ∀ t ∉ Set.Ico (0 : ℝ) 8, err2Phi t = 0 := fun t ht ↦ by
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at ht
    simp only [err2Phi, err2PhiReal]
    rcases ht with hlt | hge
    · rw [ite_eq_left_iff.mpr (fun h ↦ by linarith), Complex.ofReal_zero]
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · split_ifs; all_goals try linarith
        rw [show Real.pi * 8 / 2 = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.cos_int_mul_pi]
        norm_num
      · split_ifs; all_goals try linarith
        exact Complex.ofReal_zero
  have him : ∀ t : ℝ, (err2Phi t).im = 0 := fun t ↦ Complex.ofReal_im _
  have hc1 : ContDiff ℝ 1 err2Phi := by
    have hdiff : Differentiable ℝ err2PhiReal := fun x ↦ (hasDerivAt_err2PhiReal x).differentiableAt
    have hd : deriv err2PhiReal = err2PhiDerivReal :=
      funext fun x ↦ (hasDerivAt_err2PhiReal x).deriv
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_one_iff_deriv.mpr ⟨hdiff, hd.symm ▸ continuous_err2PhiDerivReal⟩)
  have hderiv : ∀ x : ℝ, HasDerivAt err2Phi (err2PhiDeriv x) x := fun x ↦
    (hasDerivAt_err2PhiReal x).ofReal_comp
  have hint : IntervalIntegrable err2PhiDeriv volume 0 8 :=
    (Complex.continuous_ofReal.comp continuous_err2PhiDerivReal).intervalIntegrable 0 8
  have hper : err2Phi 0 = err2Phi 8 := by
    rw [hsupp 8 (by simp), err2Phi, err2PhiReal]; simp
  have hbound : ∀ x : ℝ, ‖err2PhiDeriv x‖ ≤ Real.pi / 2 := fun x ↦ by
    rw [err2PhiDeriv, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [err2PhiDerivReal]
    split_ifs
    · simpa [abs_zero] using div_nonneg Real.pi_pos.le (by norm_num)
    · rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      exact mul_le_of_le_one_right (div_nonneg Real.pi_pos.le (by norm_num))
        (Real.abs_sin_le_one _)
    · simpa [abs_zero] using div_nonneg Real.pi_pos.le (by norm_num)
  have hsupp_Icc : ∀ t ∉ Set.Icc (0 : ℝ) 8, err2Phi t = 0 := fun t ht ↦
    hsupp t (fun h ↦ ht ⟨h.1, h.2.le⟩)
  have hcoeff2 : fourierSeriesCoeff h8 err2Phi 2 = -(1 / 2 : ℂ) := by
    let f : ℤ → ℝ → ℂ := fun j t ↦
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / ((8 : ℝ) : ℂ))
    let g : ℝ → ℂ := fun t ↦ f 0 t + (-(1 / 2 : ℂ) * f 2 t + -(1 / 2 : ℂ) * f (-2) t)
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 8, err2Phi t = g t := fun t ⟨ht0, ht8⟩ ↦ by
      have hreal : err2PhiReal t = 1 - Real.cos (Real.pi * t / 2) := by
        dsimp only [err2PhiReal]
        rcases eq_or_lt_of_le ht0 with rfl | h0
        · simp
        · split_ifs <;> linarith
      rw [err2Phi, hreal, Complex.ofReal_sub, Complex.ofReal_one,
        ofReal_cos_eq_half_exp (Real.pi * t / 2)]
      dsimp only [g, f]
      have h0 : 2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ) / ((8 : ℝ) : ℂ) = 0 := by
        simp
      have hp2 :
          2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) * (t : ℂ) / ((8 : ℝ) : ℂ) =
            ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hm2 :
          2 * (Real.pi : ℂ) * Complex.I * ((-2 : ℤ) : ℂ) * (t : ℂ) / ((8 : ℝ) : ℂ) =
            -((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h0, Complex.exp_zero, hp2, hm2]; ring
    have hc : ∀ j : ℤ, IntervalIntegrable (f j) volume 0 8 := fun j ↦
      Continuous.intervalIntegrable (by fun_prop) 0 8
    have h2m : IntervalIntegrable (fun t ↦ -(1 / 2 : ℂ) * f 2 t) volume 0 8 :=
      (hc 2).const_mul _
    have hm2m : IntervalIntegrable (fun t ↦ -(1 / 2 : ℂ) * f (-2) t) volume 0 8 :=
      (hc (-2)).const_mul _
    rw [fourierSeriesCoeff_congr_Icc h8 hcongr 2]
    dsimp only [g]
    rw [fourierSeriesCoeff_add h8 (hc 0) (h2m.add hm2m),
      fourierSeriesCoeff_add h8 h2m hm2m,
      fourierSeriesCoeff_const_mul h8 _ (f 2),
      fourierSeriesCoeff_const_mul h8 _ (f (-2))]
    dsimp only [f]
    rw [fourierSeriesCoeff_fourier_exp h8 0 2, fourierSeriesCoeff_fourier_exp h8 2 2,
      fourierSeriesCoeff_fourier_exp h8 (-2) 2]
    norm_num
  have hlt : (8 : ℝ) / (2 * (1 : ℝ) * Real.pi) * (Real.pi / 2) <
      ‖laplaceTransform err2Phi (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / (8 : ℂ))‖ := by
    rw [show (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / (8 : ℂ)) =
        2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / ((8 : ℝ) : ℂ) by norm_num,
      laplaceTransform_fourier_eq h8 err2Phi hsupp_Icc 2, hcoeff2]
    have hlhs : (8 : ℝ) / (2 * (1 : ℝ) * Real.pi) * (Real.pi / 2) = 2 := by
      field_simp [Real.pi_ne_zero]; ring
    have hrhs : ‖((8 : ℝ) : ℂ) * -(1 / 2 : ℂ)‖ = 4 := by
      rw [show ((8 : ℝ) : ℂ) * -(1 / 2 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hlhs, hrhs]; norm_num
  exact ⟨hsupp, him, hc1, hderiv, hint, hper, hbound, hlt⟩

/-- Concrete counterexample refuting the literal `τ / |2Mπ| * ‖φ'‖_∞` Laplace decay bound at
`SBD.tex:368`: for `τ = 8, M = 1, m = 2`, the compactly supported real `C¹` kernel
`err2Phi(t) = 1_{[0,8]}(t)(1 - cos(π t / 2))` satisfies every standing hypothesis with
`‖φ'‖_∞ = π / 2`, yet `τ / (2 * M * π) * B = 2 < 4 = ‖ℒ_φ(2π i m / τ)‖`. -/
theorem laplace_fourier_literal_bound_counterexample :
    ∃ (φ φ' : ℝ → ℂ),
      (∀ t ∉ Set.Ico (0 : ℝ) 8, φ t = 0) ∧
      (∀ t : ℝ, (φ t).im = 0) ∧
      ContDiff ℝ 1 φ ∧
      (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧
      IntervalIntegrable φ' volume 0 8 ∧
      φ 0 = φ 8 ∧
      (∀ x : ℝ, ‖φ' x‖ ≤ Real.pi / 2) ∧
      (8 : ℝ) / (2 * (1 : ℝ) * Real.pi) * (Real.pi / 2) <
        ‖laplaceTransform φ (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / (8 : ℂ))‖ := by
  obtain ⟨hsupp, him, hc1, hderiv, hint, hper, hbound, hlt⟩ := err2Phi_spec (by norm_num)
  exact ⟨err2Phi, err2PhiDeriv, hsupp, him, hc1, hderiv, hint, hper, hbound, hlt⟩

/-- Literal disproof of the `τ / |2Mπ| * ‖φ'‖_∞` Laplace bound stated in prose at `SBD.tex:368`:
even for globally `C¹`, real-valued, `[0, τ)`-supported kernels with `φ 0 = φ τ`, `0 < M < |m|`,
and `∀ x, ‖φ' x‖ ≤ B`, the literal bound missing the factor of `τ` fails. -/
theorem laplace_fourier_literal_bound_false :
    ¬ (∀ {τ : ℝ} (_hτ : 0 < τ) (φ φ' : ℝ → ℂ) (B : ℝ),
      (∀ t ∉ Set.Ico 0 τ, φ t = 0) →
      (∀ t : ℝ, (φ t).im = 0) →
      ContDiff ℝ 1 φ →
      (∀ x : ℝ, HasDerivAt φ (φ' x) x) →
      IntervalIntegrable φ' volume 0 τ →
      φ 0 = φ τ →
      (∀ x : ℝ, ‖φ' x‖ ≤ B) →
      ∀ (M : ℕ), 0 < M → ∀ (m : ℤ), (M : ℤ) < |m| →
      ‖laplaceTransform φ (2 * Real.pi * Complex.I * (m : ℂ) / (τ : ℂ))‖ ≤
        τ / (2 * (M : ℝ) * Real.pi) * B) := by
  intro hall
  obtain ⟨φ, φ', hsupp, him, hc1, hderiv, hint, hper, hbound, hlt⟩ :=
    laplace_fourier_literal_bound_counterexample
  have hle := hall (by norm_num : (0 : ℝ) < 8) φ φ' (Real.pi / 2)
    hsupp him hc1 hderiv hint hper hbound 1 (by norm_num) 2 (by norm_num)
  norm_num at hle hlt
  exact not_lt_of_ge hle hlt

private noncomputable def witnessPhi4 : ℝ → ℂ := fun t ↦
  ((2 + Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)

private lemma witnessPhi4_spec (hτ : (0 : ℝ) < 4) :
    ContDiff ℝ 1 witnessPhi4 ∧
      (∀ t : ℝ, (witnessPhi4 t).im = 0) ∧
      (∀ t : ℝ, witnessPhi4 (t + 4) = witnessPhi4 t) ∧
      (∀ k : ℤ, fourierSeriesCoeff hτ witnessPhi4 k =
        (if k = 0 then 2 else 0) + (if k = 1 then (1 / 2 : ℂ) else 0) +
          (if k = -1 then (1 / 2 : ℂ) else 0)) ∧
      (∀ m : Fin 2, fourierSeriesCoeff hτ witnessPhi4 m.val ≠ 0) ∧
      (∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ witnessPhi4 (m.val + r * 4) = 0) ∧
      Summable (fourierSeriesCoeff hτ witnessPhi4) := by
  have hc1 : ContDiff ℝ 1 witnessPhi4 := by
    have hr : ContDiff ℝ 1 (fun t : ℝ ↦ 2 + Real.cos (2 * Real.pi * t / 4)) := by
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hr
  have him : ∀ t : ℝ, (witnessPhi4 t).im = 0 := fun t ↦ Complex.ofReal_im _
  have hper : ∀ t : ℝ, witnessPhi4 (t + 4) = witnessPhi4 t := fun t ↦ by
    dsimp only [witnessPhi4]
    rw [show 2 * Real.pi * (t + 4) / 4 = 2 * Real.pi * t / 4 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hcoeff : ∀ k : ℤ, fourierSeriesCoeff hτ witnessPhi4 k =
      (if k = 0 then 2 else 0) + (if k = 1 then (1 / 2 : ℂ) else 0) +
        (if k = -1 then (1 / 2 : ℂ) else 0) := by
    intro k
    let f : ℤ → ℝ → ℂ := fun j t ↦
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) / ((4 : ℝ) : ℂ))
    have hφ_eq : witnessPhi4 =
        fun t ↦ (2 : ℂ) * f 0 t + ((1 / 2 : ℂ) * f 1 t + (1 / 2 : ℂ) * f (-1) t) := by
      ext t; dsimp only [witnessPhi4, f]
      rw [Complex.ofReal_add, Complex.ofReal_ofNat, ofReal_cos_eq_half_exp (2 * Real.pi * t / 4)]
      have h0 :
          2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ) / ((4 : ℝ) : ℂ) = 0 := by
        simp
      have hp1 :
          2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((4 : ℝ) : ℂ) =
            ((2 * Real.pi * t / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hm1 :
          2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((4 : ℝ) : ℂ) =
            -((2 * Real.pi * t / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h0, Complex.exp_zero, hp1, hm1]; ring
    have hc : ∀ j : ℤ, IntervalIntegrable (f j) volume 0 4 := fun j ↦
      Continuous.intervalIntegrable (by fun_prop) 0 4
    have h0m : IntervalIntegrable (fun t ↦ (2 : ℂ) * f 0 t) volume 0 4 := (hc 0).const_mul _
    have h1m : IntervalIntegrable (fun t ↦ (1 / 2 : ℂ) * f 1 t) volume 0 4 :=
      (hc 1).const_mul _
    have hm1m : IntervalIntegrable (fun t ↦ (1 / 2 : ℂ) * f (-1) t) volume 0 4 :=
      (hc (-1)).const_mul _
    rw [hφ_eq, fourierSeriesCoeff_add hτ h0m (h1m.add hm1m),
      fourierSeriesCoeff_add hτ h1m hm1m, fourierSeriesCoeff_const_mul hτ _ (f 0),
      fourierSeriesCoeff_const_mul hτ _ (f 1), fourierSeriesCoeff_const_mul hτ _ (f (-1))]
    dsimp only [f]
    rw [fourierSeriesCoeff_fourier_exp hτ 0 k, fourierSeriesCoeff_fourier_exp hτ 1 k,
      fourierSeriesCoeff_fourier_exp hτ (-1) k]
    split_ifs <;> ring
  have hne : ∀ m : Fin 2, fourierSeriesCoeff hτ witnessPhi4 m.val ≠ 0 := fun m ↦ by
    rw [hcoeff]; fin_cases m <;> norm_num
  have halias : ∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 →
      fourierSeriesCoeff hτ witnessPhi4 (m.val + r * 4) = 0 := by
    intro m r hr; rw [hcoeff]
    fin_cases m <;> dsimp only <;> push_cast <;>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, add_zero]
  have hsum : Summable (fourierSeriesCoeff hτ witnessPhi4) := by
    refine summable_of_ne_finset_zero (s := {-1, 0, 1}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hcoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk.2.2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1)]
    simp
  exact ⟨hc1, him, hper, hcoeff, hne, halias, hsum⟩

/-- Disproof of the compact-support formulation of Lemma 1 (`lemma:moment decomposition`,
`SBD.tex:372-377`): no kernel supported in `[0, τ)` satisfies `HasFiniteExpReprod φ T τ ν μ`. -/
theorem lemma_moment_decomp_compact_support_false {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {T τ : ℝ} (hT : 0 < T) (hτ : τ = (N : ℝ) * T)
    (φ : ℝ → ℂ) (hsupp : ∀ t ∉ Set.Ico 0 τ, φ t = 0)
    (ν : Fin M → ℂ) (μ : Matrix (Fin M) (Fin N) ℂ) :
    ¬ HasFiniteExpReprod φ T τ ν μ := by
  intro hreprod
  rw [hasFiniteExpReprod_iff] at hreprod
  let t : ℝ := ((N : ℝ) - 1 / 2) * T
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht_mem : t ∈ Set.Ico 0 τ :=
    ⟨by dsimp only [t]; nlinarith, by dsimp only [t]; rw [hτ]; nlinarith⟩
  have heq := hreprod ⟨0, hM⟩ t ht_mem
  have hrhs : ∑ n : Fin N, μ ⟨0, hM⟩ n * reflectKernel φ (t - (n.val : ℝ) * T) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [reflectKernel_apply]
    have hle : (n.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast n.isLt
    have hneg : -(t - (n.val : ℝ) * T) < 0 := by dsimp only [t]; nlinarith
    rw [hsupp _ (fun h ↦ not_lt_of_ge h.1 hneg), mul_zero]
  rw [hrhs] at heq
  exact Complex.exp_ne_zero _ heq

/-- Disproof of the literal formula `(1 / N) * diag(φ̂)⁻¹ * W_M^N` in `\eqref{eq:C formula}`
(`SBD.tex:381`): on `N = 4, M = 2, T = 1, τ = 4` and the real-valued `C¹` periodic kernel
`φ t = 2 + cos(2π t / 4)`, `U_lit` fails both `U_lit * V_4^2 * diag(d) = 4⁻¹ • 1` and
`HasFiniteExpReprod`. -/
theorem lemma_moment_decomp_wmat_false :
    let hτ : (0 : ℝ) < 4 := by norm_num
    let φ : ℝ → ℂ := fun t ↦ ((2 + Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)
    let ν : Fin 2 → ℂ := fun m ↦ 2 * Real.pi * Complex.I * (m.val : ℂ) / 4
    let d : Fin 2 → ℂ := fun m ↦ fourierSeriesCoeff hτ φ m.val
    let U_lit : Matrix (Fin 2) (Fin 4) ℂ := (4 : ℂ)⁻¹ • (Matrix.diagonal d⁻¹ * wMat 2 4)
    ContDiff ℝ 1 φ ∧ (∀ t : ℝ, (φ t).im = 0) ∧ (∀ t : ℝ, φ (t + 4) = φ t) ∧
      (∀ m : Fin 2, d m ≠ 0) ∧
      (∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * 4) = 0) ∧
      U_lit * vMat 4 2 * Matrix.diagonal d ≠ (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ HasFiniteExpReprod φ 1 4 ν U_lit := by
  extract_lets hτ φ ν d U_lit
  obtain ⟨hc1, him, hper, hcoeff, hne, halias, _⟩ := witnessPhi4_spec hτ
  change ContDiff ℝ 1 φ at hc1
  change ∀ t : ℝ, (φ t).im = 0 at him
  change ∀ t : ℝ, φ (t + 4) = φ t at hper
  change ∀ k : ℤ, fourierSeriesCoeff hτ φ k = _ at hcoeff
  change ∀ m : Fin 2, d m ≠ 0 at hne
  change ∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * 4) = 0 at halias
  have hd0 : d 0 = 2 := by dsimp only [d]; rw [hcoeff]; norm_num
  have hd1 : d 1 = (1 / 2 : ℂ) := by dsimp only [d]; rw [hcoeff]; norm_num
  have hxi2_neg : ∀ k : ℕ, xi 2 (-(k : ℤ)) = (-1 : ℂ) ^ k := fun k ↦ by
    have h1 : xi 2 (-1) = -1 := by
      rw [xi_def, show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [show -(k : ℤ) = (k : ℤ) * (-1 : ℤ) by ring, xi_mul_nat, h1]
  have hxi4_1 : xi 4 1 = Complex.I := by
    rw [xi_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp
  have hxi4_nat : ∀ n : ℕ, xi 4 (n : ℤ) = Complex.I ^ n := fun n ↦ by
    rw [show (n : ℤ) = (n : ℤ) * 1 by ring, xi_mul_nat, hxi4_1]
  have hmat_ne :
      U_lit * vMat 4 2 * Matrix.diagonal d ≠ (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, vMat_apply, Matrix.one_apply, d] at hent
    rw [Fin.sum_univ_two, ite_eq_right_iff.mpr (by decide), zero_add, Fin.sum_univ_four] at hent
    simp only [U_lit, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, wMat_apply,
      Pi.inv_apply, hd1, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
      mul_one, neg_zero, xi_zero] at hent
    rw [show (-1 : ℤ) = -(1 : ℕ) from rfl, hxi2_neg 1,
      show -(1 * (2 : ℤ)) = -(2 : ℕ) by ring, hxi2_neg 2,
      show -(1 * (3 : ℤ)) = -(3 : ℕ) by ring, hxi2_neg 3,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, hxi4_nat 1,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, hxi4_nat 2,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, hxi4_nat 3] at hent
    ring_nf at hent
    norm_num [Complex.I_sq] at hent
  have hnot_rep : ¬ HasFiniteExpReprod φ 1 4 ν U_lit := by
    intro hrep; rw [hasFiniteExpReprod_iff] at hrep
    have heq := hrep 1 0 (by norm_num : (0 : ℝ) ∈ Set.Ico 0 4)
    have hφ0 : φ 0 = 3 := by dsimp only [φ]; norm_num
    have hφ1 : φ 1 = 2 := by
      dsimp only [φ]
      rw [show 2 * Real.pi * (1 : ℝ) / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
      norm_num
    have hφ2 : φ 2 = 1 := by
      dsimp only [φ]
      rw [show 2 * Real.pi * (2 : ℝ) / 4 = Real.pi by ring, Real.cos_pi]
      norm_num
    have hφ3 : φ 3 = 2 := by
      dsimp only [φ]
      rw [show 2 * Real.pi * (3 : ℝ) / 4 = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi]
      norm_num
    rw [Fin.sum_univ_four] at heq
    simp only [U_lit, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, wMat_apply,
      reflectKernel_apply, Pi.inv_apply, hd1, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
      mul_one, zero_sub, neg_zero, neg_neg] at heq
    rw [show (-1 : ℤ) = -(1 : ℕ) from rfl, hxi2_neg 1,
      show -(1 * (2 : ℤ)) = -(2 : ℕ) by ring, hxi2_neg 2,
      show -(1 * (3 : ℤ)) = -(3 : ℕ) by ring, hxi2_neg 3,
      hφ0, hφ1, hφ2, hφ3] at heq
    dsimp only [ν] at heq; simp only [Complex.ofReal_zero, mul_zero, zero_div,
      Complex.exp_zero] at heq
    norm_num at heq
  exact ⟨hc1, him, hper, hne, halias, hmat_ne, hnot_rep⟩

/-! ### 4. Sharp repairs of Lemma 1 and canonical moment matrix -/

private lemma integral_exp_fourier_diff {τ : ℝ} (hτ : 0 < τ) (k : ℤ) :
    ∫ t in (0 : ℝ)..τ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ)) =
      if k = 0 then (τ : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / (τ : ℂ)
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hc : c ≠ 0 := by
      dsimp only [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk, hτC]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))) t := fun t _ ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa [mul_comm] using (hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const c
      have hdiv := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hmul).div_const c
      have harg : c * (t : ℂ) = 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ) := by
        dsimp only [c]; ring
      simpa [harg, mul_div_cancel_right₀ _ hc] using hdiv
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ)))
        volume 0 τ := Continuous.intervalIntegrable (by fun_prop) 0 τ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show c * (τ : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [c]; field_simp [hτC],
      Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Sharp repair A of Lemma 1 (`\eqref{eq:moment relation}`): if `φ` is continuous and `τ`-periodic
(`τ = N * T`) and `μ` satisfies `HasFiniteExpReprod φ T τ ν μ` for `ν m = 2π i m / N`, then
`μ * V_N^M * diag(φ̂) = N⁻¹ • 1`. -/
theorem moment_matrix_eq_of_periodic_reprod {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) (hτ_eq : τ = (N : ℝ) * T)
    (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_per : ∀ t : ℝ, φ (t + τ) = φ t)
    (ν : Fin M → ℂ)
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    (μ : Matrix (Fin M) (Fin N) ℂ) (hreprod : HasFiniteExpReprod φ T τ ν μ) :
    μ * vMat N M * Matrix.diagonal (fun m : Fin M ↦ fourierSeriesCoeff hτ φ m.val) =
      ((N : ℂ)⁻¹) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [hasFiniteExpReprod_iff] at hreprod
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  ext m l
  have hI_lhs :
      ∫ t in (0 : ℝ)..τ, (∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T)) *
          Complex.exp (ν l * (t : ℂ) / (T : ℂ)) = if m = l then (τ : ℂ) else 0 := by
    have hcongr : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 τ →
        (∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T)) *
            Complex.exp (ν l * (t : ℂ) / (T : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((l.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) *
            (t : ℂ) / (τ : ℂ)) := by
      have hne_tau : ∀ᵐ t : ℝ ∂volume, t ≠ τ := by
        rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
      filter_upwards [hne_tau] with t ht_ne ht_mem
      rw [Set.uIoc_of_le hτ.le] at ht_mem
      rw [← hreprod m t ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩, ← Complex.exp_add]
      congr 1; rw [hν m, hν l, hτ_eq]; push_cast; field_simp [hNC, hTC]; ring
    rw [intervalIntegral.integral_congr_ae hcongr,
      integral_exp_fourier_diff hτ ((l.val : ℤ) - (m.val : ℤ))]
    by_cases hml : m = l
    · subst hml; simp
    · simp [hml, show (l.val : ℤ) - (m.val : ℤ) ≠ 0 from fun h ↦ hml (Fin.ext (by omega))]
  have hI_rhs :
      ∫ t in (0 : ℝ)..τ, (∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T)) *
          Complex.exp (ν l * (t : ℂ) / (T : ℂ)) = (τ : ℂ) * (N : ℂ) *
        (μ * vMat N M * Matrix.diagonal (fun k : Fin M ↦ fourierSeriesCoeff hτ φ k.val)) m l := by
    have hint_n : ∀ n ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun t : ℝ ↦
        μ m n * (reflectKernel φ (t - (n.val : ℝ) * T) * Complex.exp (ν l * (t : ℂ) / (T : ℂ))))
        volume 0 τ := fun n _ ↦ by
      have hcont_r : Continuous (fun t : ℝ ↦ reflectKernel φ (t - (n.val : ℝ) * T)) := by
        simp_rw [reflectKernel_apply]; exact hφ_cont.comp (by fun_prop)
      exact Continuous.intervalIntegrable (continuous_const.mul (hcont_r.mul (by fun_prop))) 0 τ
    rw [show (fun t : ℝ ↦ (∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T)) *
        Complex.exp (ν l * (t : ℂ) / (T : ℂ))) = fun t : ℝ ↦ ∑ n : Fin N,
        μ m n * (reflectKernel φ (t - (n.val : ℝ) * T) * Complex.exp (ν l * (t : ℂ) / (T : ℂ))) by
      ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ by ring,
      intervalIntegral.integral_finsetSum hint_n]
    have hterm_n : ∀ n : Fin N, (∫ t in (0 : ℝ)..τ, μ m n *
        (reflectKernel φ (t - (n.val : ℝ) * T) * Complex.exp (ν l * (t : ℂ) / (T : ℂ)))) =
        (τ : ℂ) * μ m n * xi N ((n.val : ℤ) * (l.val : ℤ)) * fourierSeriesCoeff hτ φ l.val := by
      intro n; rw [intervalIntegral.integral_const_mul]
      let g : ℝ → ℂ := fun u ↦ φ (u + (n.val : ℝ) * T) *
        Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (u : ℂ) / (τ : ℂ))
      have hg_neg : ∀ t : ℝ, reflectKernel φ (t - (n.val : ℝ) * T) *
          Complex.exp (ν l * (t : ℂ) / (T : ℂ)) = g (-t) := fun t ↦ by
        rw [reflectKernel_apply, hν l]; dsimp only [g]
        rw [hτ_eq, show -(t - (n.val : ℝ) * T) = -t + (n.val : ℝ) * T by ring]
        congr 2; push_cast; ring
      have hg_per : Function.Periodic g τ := fun u ↦ by
        dsimp only [g]
        rw [show (u + τ) + (n.val : ℝ) * T = (u + (n.val : ℝ) * T) + τ by ring, hφ_per,
          show -2 * (Real.pi : ℂ) * Complex.I * (l.val : ℂ) * ((u + τ : ℝ) : ℂ) / (τ : ℂ) =
            -2 * (Real.pi : ℂ) * Complex.I * (l.val : ℂ) * (u : ℂ) / (τ : ℂ) +
              ((-(l.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; field_simp [hτC]; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hshift_eq : ∫ t in (0 : ℝ)..τ, g (-t) = ∫ v in (0 : ℝ)..τ, g (v - (n.val : ℝ) * T) := by
        rw [intervalIntegral.integral_comp_neg g, neg_zero]
        have hper_shift := hg_per.intervalIntegral_add_eq (-τ) (-(n.val : ℝ) * T)
        rw [neg_add_cancel] at hper_shift
        rw [hper_shift, intervalIntegral.integral_comp_sub_right g ((n.val : ℝ) * T)]
        congr 1 <;> ring
      have hg_sub : ∀ v : ℝ, g (v - (n.val : ℝ) * T) = xi N ((n.val : ℤ) * (l.val : ℤ)) *
          (φ v * Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (v : ℂ) / (τ : ℂ))) := by
        intro v; dsimp only [g]
        rw [show (v - (n.val : ℝ) * T) + (n.val : ℝ) * T = v by ring, xi_def]
        have hexp :
            Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) *
                ((v - (n.val : ℝ) * T : ℝ) : ℂ) / (τ : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * ((n.val * l.val : ℤ) : ℂ) / (N : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (v : ℂ) / (τ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; rw [hτ_eq]; push_cast; field_simp [hNC, hTC]; ring
        rw [hexp]; ring
      have hint_sub : ∫ v in (0 : ℝ)..τ, g (v - (n.val : ℝ) * T) =
          xi N ((n.val : ℤ) * (l.val : ℤ)) * ((τ : ℂ) * fourierSeriesCoeff hτ φ l.val) := by
        simp_rw [hg_sub, intervalIntegral.integral_const_mul,
          fourierSeriesCoeff_eq_integral hτ φ l.val, Int.cast_natCast]
        rw [← mul_assoc (τ : ℂ), mul_inv_cancel₀ hτC, one_mul]
      simp_rw [hg_neg]; rw [hshift_eq, hint_sub]; ring
    simp_rw [hterm_n]
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [vMat_apply]; field_simp [hNC]
  have heq_all : (τ : ℂ) * (N : ℂ) *
      (μ * vMat N M * Matrix.diagonal (fun k : Fin M ↦ fourierSeriesCoeff hτ φ k.val)) m l =
      if m = l then (τ : ℂ) else 0 := hI_rhs.symm.trans hI_lhs
  have hτN : (τ : ℂ) * (N : ℂ) ≠ 0 := mul_ne_zero hτC hNC
  by_cases hml : m = l
  · subst hml; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at heq_all
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one]
    exact mul_left_cancel₀ hτN (by rw [heq_all]; field_simp [hNC])
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hml)] at heq_all
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hml, ↓reduceIte, mul_zero]
    exact (mul_eq_zero.mp heq_all).resolve_left hτN

/-- Corrected canonical moment matrix
$\mathbf{U} = \frac{1}{N} \mathrm{diag}(\breve{\varphi})^{-1} (\mathbf{W}_N^M)^{\top}$
repairing `\eqref{eq:C formula}` (`SBD.tex:381`). -/
noncomputable def canonicalMomentMatrix {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) (φ : ℝ → ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  ((N : ℂ)⁻¹) •
    (Matrix.diagonal (fun m : Fin M ↦ (fourierSeriesCoeff hτ φ m.val)⁻¹) * (wMat N M)ᵀ)

theorem canonicalMomentMatrix_def {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) (φ : ℝ → ℂ) :
    canonicalMomentMatrix hτ N M φ = ((N : ℂ)⁻¹) •
      (Matrix.diagonal (fun m : Fin M ↦ (fourierSeriesCoeff hτ φ m.val)⁻¹) * (wMat N M)ᵀ) := by
  unfold canonicalMomentMatrix; rfl

@[simp]
theorem canonicalMomentMatrix_apply {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) (φ : ℝ → ℂ)
    (m : Fin M) (n : Fin N) :
    canonicalMomentMatrix hτ N M φ m n =
      (N : ℂ)⁻¹ * ((fourierSeriesCoeff hτ φ m.val)⁻¹ * xi N (-(n.val * m.val : ℤ))) := by
  simp [canonicalMomentMatrix_def, wMat_apply]

/-- Right-inverse identity for `canonicalMomentMatrix` when `M ≤ N` and all in-band Fourier
coefficients are nonzero. -/
theorem canonicalMomentMatrix_mul_eq_one {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 0 < N) (hMN : M ≤ N) (φ : ℝ → ℂ)
    (hcoeff : ∀ m : Fin M, fourierSeriesCoeff hτ φ m.val ≠ 0) :
    canonicalMomentMatrix hτ N M φ * vMat N M *
        Matrix.diagonal (fun m : Fin M ↦ fourierSeriesCoeff hτ φ m.val) =
      ((N : ℂ)⁻¹) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext m l
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hsum : ∑ n : Fin N, canonicalMomentMatrix hτ N M φ m n * vMat N M n l =
      (fourierSeriesCoeff hτ φ m.val)⁻¹ * (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
        ∑ n : Fin N, xi N ((n.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [canonicalMomentMatrix_apply, vMat_apply]
    have hxi : xi N (-(n.val * m.val : ℤ)) * xi N (n.val * l.val : ℤ) =
        xi N ((n.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) := by rw [← xi_add]; congr 1; ring
    calc
      (N : ℂ)⁻¹ * ((fourierSeriesCoeff hτ φ m.val)⁻¹ * xi N (-(n.val * m.val : ℤ))) *
          ((N : ℂ)⁻¹ * xi N (n.val * l.val : ℤ))
          = (fourierSeriesCoeff hτ φ m.val)⁻¹ * (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
              (xi N (-(n.val * m.val : ℤ)) * xi N (n.val * l.val : ℤ)) := by ring
      _ = _ := by rw [hxi]
  rw [hsum, sum_xi_diff_eq_ite hN (lt_of_lt_of_le l.isLt hMN) (lt_of_lt_of_le m.isLt hMN)]
  by_cases hml : m = l
  · subst hml; simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    field_simp [hcoeff m, hNC]
  · have hml_val : l.val ≠ m.val := fun h ↦ hml (Fin.ext h.symm)
    simp [hml, hml_val]

private lemma vMat_mul_wMat_transpose {N : ℕ} (hN : 0 < N) :
    vMat N N * (wMat N N)ᵀ = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext n₁ n₂
  rw [Matrix.mul_apply]
  have hsum : ∑ m : Fin N, vMat N N n₁ m * (wMat N N)ᵀ m n₂ =
      (N : ℂ)⁻¹ * ∑ m : Fin N, xi N ((m.val : ℤ) * ((n₁.val : ℤ) - (n₂.val : ℤ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [vMat_apply, Matrix.transpose_apply, wMat_apply, mul_assoc, ← xi_add]
    congr 2; ring
  rw [hsum, sum_xi_diff_eq_ite hN n₁.isLt n₂.isLt]
  by_cases hn : n₁ = n₂
  · subst hn; simp [hNC]
  · have hn_val : n₁.val ≠ n₂.val := fun h ↦ hn (Fin.ext h)
    simp [hn, hn_val]

/-- Uniqueness of the reproducing moment matrix when `M = N` and all Fourier coefficients
`fourierSeriesCoeff hτ φ m.val` are nonzero. -/
theorem canonicalMomentMatrix_unique_of_eq {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 0 < N) (hMN : M = N) {T : ℝ} (hT : 0 < T) (hτ_eq : τ = (N : ℝ) * T)
    (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_per : ∀ t : ℝ, φ (t + τ) = φ t)
    (ν : Fin M → ℂ)
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    (hcoeff : ∀ m : Fin M, fourierSeriesCoeff hτ φ m.val ≠ 0)
    (μ : Matrix (Fin M) (Fin N) ℂ) (hreprod : HasFiniteExpReprod φ T τ ν μ) :
    μ = canonicalMomentMatrix hτ N M φ := by
  subst hMN
  have hmat := moment_matrix_eq_of_periodic_reprod hτ hN hT hτ_eq φ hφ_cont hφ_per
    ν hν μ hreprod
  let d : Fin M → ℂ := fun m ↦ fourierSeriesCoeff hτ φ m.val
  have hmul := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦
      X * (Matrix.diagonal d⁻¹ * (wMat M M)ᵀ)) hmat
  have hd_inv : Matrix.diagonal d * Matrix.diagonal d⁻¹ = (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simpa [d] using mul_inv_cancel₀ (hcoeff i)
    · simp [hij]
  calc
    μ = μ * (1 : Matrix (Fin M) (Fin M) ℂ) := by rw [Matrix.mul_one]
    _ = μ * (vMat M M * (wMat M M)ᵀ) := by rw [vMat_mul_wMat_transpose hN]
    _ = μ * (vMat M M * (Matrix.diagonal d * Matrix.diagonal d⁻¹) * (wMat M M)ᵀ) := by
        rw [hd_inv, Matrix.mul_one]
    _ = (μ * vMat M M * Matrix.diagonal d) * (Matrix.diagonal d⁻¹ * (wMat M M)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (((M : ℂ)⁻¹) • (1 : Matrix (Fin M) (Fin M) ℂ)) * (Matrix.diagonal d⁻¹ * (wMat M M)ᵀ) :=
        hmul
    _ = canonicalMomentMatrix hτ M M φ := by
        rw [Matrix.smul_mul, Matrix.one_mul, canonicalMomentMatrix_def]; rfl

/-- Sufficiency of `canonicalMomentMatrix` under the aliasing-free Fourier spectrum condition
`∀ m : Fin M, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * N) = 0` and summable Fourier
coefficients. -/
theorem canonicalMomentMatrix_reproduces {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) (hτ_eq : τ = (N : ℝ) * T)
    (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_per : ∀ t : ℝ, φ (t + τ) = φ t)
    (ν : Fin M → ℂ)
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    (hcoeff : ∀ m : Fin M, fourierSeriesCoeff hτ φ m.val ≠ 0)
    (halias : ∀ m : Fin M, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * N) = 0)
    (hsum : Summable (fourierSeriesCoeff hτ φ)) :
    HasFiniteExpReprod φ T τ ν (canonicalMomentMatrix hτ N M φ) := by
  have : Fact (0 < τ) := ⟨hτ⟩
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hcomp_cont : Continuous (fun x : ℝ ↦ Function.Periodic.lift hφ_per (x : AddCircle τ)) := by
    rw [show (fun x : ℝ ↦ Function.Periodic.lift hφ_per (x : AddCircle τ)) = φ from
      funext (Function.Periodic.lift_coe hφ_per)]
    exact hφ_cont
  let f : C(AddCircle τ, ℂ) :=
    ⟨Function.Periodic.lift hφ_per, continuous_coinduced_dom.mpr hcomp_cont⟩
  have hf_coeff : fourierCoeff (T := τ) f = fourierSeriesCoeff hτ φ := by
    ext k
    rw [fourierCoeff_eq_intervalIntegral f k 0, fourierSeriesCoeff_eq_integral hτ φ k,
      zero_add, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    change fourier (-k) (x : AddCircle τ) * Function.Periodic.lift hφ_per (x : AddCircle τ) = _
    rw [Function.Periodic.lift_coe hφ_per x, mul_comm, fourier_neg_mul_apply]
  have hsum_f : Summable (fourierCoeff (T := τ) f) := by rwa [hf_coeff]
  have hpointwise : ∀ x : ℝ, HasSum (fun k : ℤ ↦ fourierSeriesCoeff hτ φ k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (τ : ℂ))) (φ x) := by
    intro x
    have hs := has_pointwise_sum_fourier_series_of_summable hsum_f (x : AddCircle τ)
    change HasSum _ (Function.Periodic.lift hφ_per (x : AddCircle τ)) at hs
    rw [Function.Periodic.lift_coe hφ_per x] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, hf_coeff, fourier_coe_apply, mul_comm]
  rw [hasFiniteExpReprod_iff]
  intro m t _
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)), HasSum (fun k : ℤ ↦
      canonicalMomentMatrix hτ N M φ m n * (fourierSeriesCoeff hτ φ k * Complex.exp
        (2 * Real.pi * Complex.I * (k : ℂ) * (((n.val : ℝ) * T - t : ℝ) : ℂ) / (τ : ℂ))))
      (canonicalMomentMatrix hτ N M φ m n * reflectKernel φ (t - (n.val : ℝ) * T)) := fun n _ ↦ by
    rw [reflectKernel_apply, show -(t - (n.val : ℝ) * T) = (n.val : ℝ) * T - t by ring]
    exact (hpointwise ((n.val : ℝ) * T - t)).mul_left _
  have hsum_comb := hasSum_sum hterm
  have hcomb_simp :
      (fun k : ℤ ↦ ∑ n : Fin N, canonicalMomentMatrix hτ N M φ m n * (fourierSeriesCoeff hτ φ k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((n.val : ℝ) * T - t : ℝ) : ℂ) /
          (τ : ℂ)))) =
        fun k : ℤ ↦ if k = (m.val : ℤ) then Complex.exp (-ν m * (t : ℂ) / (T : ℂ)) else 0 := by
    ext k
    have hinner :
        (∑ n : Fin N, canonicalMomentMatrix hτ N M φ m n * (fourierSeriesCoeff hτ φ k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((n.val : ℝ) * T - t : ℝ) : ℂ) /
            (τ : ℂ)))) =
          ((fourierSeriesCoeff hτ φ m.val)⁻¹ * fourierSeriesCoeff hτ φ k *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))) *
            ((N : ℂ)⁻¹ * ∑ n : Fin N, xi N ((n.val : ℤ) * (k - (m.val : ℤ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [canonicalMomentMatrix_apply]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((n.val : ℝ) * T - t : ℝ) : ℂ) /
              (τ : ℂ)) = xi N ((n.val : ℤ) * k) *
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ)) := by
        rw [xi_def, ← Complex.exp_add]; congr 1; rw [hτ_eq]; push_cast; field_simp [hNC, hTC]; ring
      have hxi : xi N (-(n.val * m.val : ℤ)) * xi N ((n.val : ℤ) * k) =
          xi N ((n.val : ℤ) * (k - (m.val : ℤ))) := by rw [← xi_add]; congr 1; ring
      rw [hexp]; calc
        (N : ℂ)⁻¹ * ((fourierSeriesCoeff hτ φ m.val)⁻¹ * xi N (-(n.val * m.val : ℤ))) *
            (fourierSeriesCoeff hτ φ k * (xi N ((n.val : ℤ) * k) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))))
            = ((fourierSeriesCoeff hτ φ m.val)⁻¹ * fourierSeriesCoeff hτ φ k *
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (τ : ℂ))) *
              ((N : ℂ)⁻¹ * (xi N (-(n.val * m.val : ℤ)) * xi N ((n.val : ℤ) * k))) := by ring
        _ = _ := by rw [hxi]
    rw [hinner, sum_xi_mul_eq_ite hN (k - (m.val : ℤ))]
    by_cases hkm : k = (m.val : ℤ)
    · subst hkm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (N : ℤ) ∣ ((m.val : ℤ) - m.val)) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inv_mul_cancel₀ (hcoeff m), one_mul,
        inv_mul_cancel₀ hNC, mul_one, hν m, hτ_eq]
      congr 1; push_cast; field_simp [hNC, hTC]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm)]
      by_cases hdvd : (N : ℤ) ∣ (k - (m.val : ℤ))
      · obtain ⟨r, hr⟩ := hdvd
        have hr0 : r ≠ 0 := fun hr0 ↦ by subst hr0; apply hkm; omega
        rw [show k = (m.val : ℤ) + r * (N : ℤ) by linarith, halias m r hr0,
          mul_zero, zero_mul, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), mul_zero, mul_zero]
  rw [hcomb_simp] at hsum_comb
  exact HasSum.unique (hasSum_ite_eq (m.val : ℤ) (Complex.exp (-ν m * (t : ℂ) / (T : ℂ)))) hsum_comb

/-- Concrete `N = 4, M = 2, T = 1, τ = 4` real-valued `C¹` periodic kernel showing that when
`M < N`, the moment matrix `μ` satisfying `HasFiniteExpReprod φ 1 4 ν μ` is not uniquely
determined. -/
theorem lemma_moment_decomp_nonunique_of_lt :
    let hτ : (0 : ℝ) < 4 := by norm_num
    ∃ (φ : ℝ → ℂ) (ν : Fin 2 → ℂ) (μ₁ μ₂ : Matrix (Fin 2) (Fin 4) ℂ),
      ContDiff ℝ 1 φ ∧ (∀ t : ℝ, (φ t).im = 0) ∧ (∀ t : ℝ, φ (t + 4) = φ t) ∧
      (∀ m : Fin 2, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / 4) ∧
      (∀ m : Fin 2, fourierSeriesCoeff hτ φ m.val ≠ 0) ∧
      (∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * 4) = 0) ∧
      Summable (fourierSeriesCoeff hτ φ) ∧
      μ₁ ≠ μ₂ ∧ HasFiniteExpReprod φ 1 4 ν μ₁ ∧ HasFiniteExpReprod φ 1 4 ν μ₂ := by
  extract_lets hτ
  let ν : Fin 2 → ℂ := fun m ↦ 2 * Real.pi * Complex.I * (m.val : ℂ) / 4
  let μ₁ : Matrix (Fin 2) (Fin 4) ℂ := canonicalMomentMatrix hτ 4 2 witnessPhi4
  let μ₂ : Matrix (Fin 2) (Fin 4) ℂ :=
    μ₁ + Matrix.of fun (_ : Fin 2) (n : Fin 4) ↦ xi 4 (2 * (n.val : ℤ))
  obtain ⟨hc1, him, hper, _, hcoeff_ne, halias, hsum⟩ := witnessPhi4_spec hτ
  have hν : ∀ m : Fin 2, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / 4 := fun _ ↦ rfl
  have hrep1 := canonicalMomentMatrix_reproduces hτ (N := 4) (M := 2) (T := 1) (by norm_num)
    (by norm_num) (by norm_num) witnessPhi4 hc1.continuous hper ν hν hcoeff_ne halias hsum
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℂ ↦ M 0 0) h
    dsimp only [μ₂] at hent
    simp only [Matrix.add_apply, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
      xi_zero] at hent
    have h1 : (1 : ℂ) = 0 := by linear_combination -hent
    norm_num at h1
  have hrep2 : HasFiniteExpReprod witnessPhi4 1 4 ν μ₂ := by
    rw [hasFiniteExpReprod_iff] at hrep1 ⊢
    intro m t ht; rw [hrep1 m t ht]
    have hnull :
        ∑ n : Fin 4, xi 4 (2 * (n.val : ℤ)) * reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1) =
          0 := by
      have hterm : ∀ n : Fin 4,
          xi 4 (2 * (n.val : ℤ)) * reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1) =
            2 * xi 4 ((n.val : ℤ) * 2) +
              ((1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) / 4)) *
                xi 4 ((n.val : ℤ) * 3) +
              ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 4)) *
                xi 4 ((n.val : ℤ) * 1) := by
        intro n
        rw [reflectKernel_apply]
        dsimp only [witnessPhi4]
        rw [Complex.ofReal_add, Complex.ofReal_ofNat,
          ofReal_cos_eq_half_exp (2 * Real.pi * (-(t - (n.val : ℝ) * 1)) / 4)]
        have hp : Complex.exp (((2 * Real.pi * (-(t - (n.val : ℝ) * 1)) / 4 : ℝ) : ℂ) *
            Complex.I) =
            xi 4 (n.val : ℤ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) / 4) := by
          rw [xi_def, ← Complex.exp_add]; congr 1; push_cast; ring
        have hm : Complex.exp (-((2 * Real.pi * (-(t - (n.val : ℝ) * 1)) / 4 : ℝ) : ℂ) *
            Complex.I) =
            xi 4 (-(n.val : ℤ)) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 4) := by
          rw [xi_def, ← Complex.exp_add]; congr 1; push_cast; ring
        have hx2 : xi 4 (2 * (n.val : ℤ)) = xi 4 ((n.val : ℤ) * 2) := by
          congr 1; ring
        have hx3 : xi 4 (2 * (n.val : ℤ)) * xi 4 (n.val : ℤ) = xi 4 ((n.val : ℤ) * 3) := by
          rw [← xi_add]; congr 1; ring
        have hx1 : xi 4 (2 * (n.val : ℤ)) * xi 4 (-(n.val : ℤ)) =
            xi 4 ((n.val : ℤ) * 1) := by
          rw [← xi_add]; congr 1; ring
        rw [hp, hm, ← hx2, ← hx3, ← hx1]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 := sum_xi_mul_eq_ite (N := 4) (by norm_num) 1
      have hs2 := sum_xi_mul_eq_ite (N := 4) (by norm_num) 2
      have hs3 := sum_xi_mul_eq_ite (N := 4) (by norm_num) 3
      rw [ite_eq_right_iff.mpr (by decide)] at hs1 hs2 hs3
      rw [hs1, hs2, hs3, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    calc
      ∑ n : Fin 4, μ₁ m n * reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1)
          = ∑ n : Fin 4, μ₁ m n * reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1) +
              ∑ n : Fin 4, xi 4 (2 * (n.val : ℤ)) *
                reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1) := by
            rw [hnull, add_zero]
      _ = ∑ n : Fin 4, μ₂ m n * reflectKernel witnessPhi4 (t - (n.val : ℝ) * 1) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [μ₂]; simp only [Matrix.add_apply, Matrix.of_apply]; ring
  exact ⟨witnessPhi4, ν, μ₁, μ₂, hc1, him, hper, hν, hcoeff_ne, halias, hsum, hne, hrep1, hrep2⟩

/-- Non-vacuity witness for the repaired Lemma 1 hypotheses with `M = 2, N = 4, T = 1, τ = 4`
and the real-valued `C¹` periodic kernel `φ t = 2 + cos(2π t / 4)`. -/
theorem strangFix_lemma1_nonvacuous :
    let hτ : (0 : ℝ) < 4 := by norm_num
    ∃ (φ : ℝ → ℂ) (ν : Fin 2 → ℂ) (μ : Matrix (Fin 2) (Fin 4) ℂ),
      ContDiff ℝ 1 φ ∧ (∀ t : ℝ, (φ t).im = 0) ∧ (∀ t : ℝ, φ (t + 4) = φ t) ∧
      (∀ m : Fin 2, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / 4) ∧
      (∀ m : Fin 2, fourierSeriesCoeff hτ φ m.val ≠ 0) ∧
      (∀ m : Fin 2, ∀ r : ℤ, r ≠ 0 → fourierSeriesCoeff hτ φ (m.val + r * 4) = 0) ∧
      Summable (fourierSeriesCoeff hτ φ) ∧
      HasFiniteExpReprod φ 1 4 ν μ ∧
      μ * vMat 4 2 * Matrix.diagonal (fun m : Fin 2 ↦ fourierSeriesCoeff hτ φ m.val) =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  extract_lets hτ
  let ν : Fin 2 → ℂ := fun m ↦ 2 * Real.pi * Complex.I * (m.val : ℂ) / 4
  obtain ⟨hc1, him, hper, _, hcoeff_ne, halias, hsum⟩ := witnessPhi4_spec hτ
  have hν : ∀ m : Fin 2, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / 4 := fun _ ↦ rfl
  exact ⟨witnessPhi4, ν, canonicalMomentMatrix hτ 4 2 witnessPhi4, hc1, him, hper, hν, hcoeff_ne,
    halias, hsum, canonicalMomentMatrix_reproduces hτ (N := 4) (M := 2) (T := 1) (by norm_num)
      (by norm_num) (by norm_num) witnessPhi4 hc1.continuous hper ν hν hcoeff_ne halias hsum,
    canonicalMomentMatrix_mul_eq_one hτ (N := 4) (M := 2) (by norm_num) (by norm_num)
      witnessPhi4 hcoeff_ne⟩

end Papers.arxiv_2411_00893
