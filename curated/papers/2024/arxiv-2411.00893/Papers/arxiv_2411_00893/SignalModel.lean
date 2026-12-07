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
public import Papers.arxiv_2411_00893.PronyRecovery

/-!
# Sparse Signal Model and Rational Dirichlet Representations

This module formalizes the continuous-to-discrete Fourier bridge and the rational Dirichlet spike
representation for `arXiv:2411.00893v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* Fourier expansions and DFT bridge: `bandlimited_eq_sum_fourier`, `oneSided_eq_sum_fourier`,
  `dftVec_circConv_eq_mul`, `vMat_mul_wMat`, `wMat_mul_vMat`, `vMat_mulVec_dftVec`, `dftVec_inj`,
  `circulant_dft_diag`, `dftVec_bandlimited_eq`, `dftVec_oneSided_eq`.
* Literal counterexample and refutation: `prop_signal_model_counterexample`,
  `prop_signal_model_counterexample_at_zero`, `not_prop_signal_model`.
* Sharp repairs: `signal_model_one_sided_eq`, `signal_model_nyquist_modulated_eq`.
* Partial-fraction and Prony filter relations: `rationalSpikeModel_eq_eval_div`,
  `modulatedRationalSpikeModel_eq_eval_div`, `natDegree_pPolyOfNodes_le`,
  `natDegree_qPolyOfNodes_le`, `isRoot_qPolyOfNodes_inv`, `isRoot_qPolyOfNodes_iff`,
  `qPolyOfNodes_eval_inv_eq_pronyFilterEval`, `qPolyOfNodes_coeff_eq_pronyFilterCoeffs`,
  `qPolyOfNodes_eval_inv_eq_pronyFilterEval_coeffs`, `signal_model_real_nonvacuous`.

## Source correspondence

* `\eqref{eq:bh}` (`SBD.tex:472-477`): `dftVec_bandlimited_eq`, `dftVec_oneSided_eq`.
* `\eqref{eq:DFT model}` (`SBD.tex:494-498`) and circulant DFT bridge: `dftVec_circConv_eq_mul`,
  `vMat_mul_wMat`, `wMat_mul_vMat`, `vMat_mulVec_dftVec`, `dftVec_inj`, `circulant_dft_diag`.
* `thm:signal model` and `\eqref{eq:circ model}` (`SBD.tex:446-510`): literal counterexample
  `prop_signal_model_counterexample_at_zero`, `prop_signal_model_counterexample`,
  `not_prop_signal_model`; sharp repairs `signal_model_one_sided_eq`,
  `signal_model_nyquist_modulated_eq`, `signal_model_real_nonvacuous`.
* Partial-fraction and Prony-filter bridge (`SBD.tex:506-515`): `rationalSpikeModel_eq_eval_div`,
  `modulatedRationalSpikeModel_eq_eval_div`, `natDegree_pPolyOfNodes_le`,
  `natDegree_qPolyOfNodes_le`, `isRoot_qPolyOfNodes_inv`, `isRoot_qPolyOfNodes_iff`,
  `qPolyOfNodes_eval_inv_eq_pronyFilterEval`, `qPolyOfNodes_coeff_eq_pronyFilterCoeffs`,
  `qPolyOfNodes_eval_inv_eq_pronyFilterEval_coeffs`.
* See `README.md#formalization-notes` for details of the scaling and mode-indexing
  discrepancy in `\eqref{eq:bh}` and `\eqref{eq:circ model}`.
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate ContDiff Matrix Polynomial Real
open Complex MeasureTheory

/-! ### 1. Roots-of-unity algebra, Fourier series, and DFT sampling bridge -/

private lemma xi_add (N : ℕ) (a b : ℤ) : xi N (a + b) = xi N a * xi N b := by
  rw [xi_def, xi_def, xi_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma xi_mul_nat (N : ℕ) (n : ℕ) (m : ℤ) : xi N ((n : ℤ) * m) = (xi N m) ^ n := by
  rw [xi_def, xi_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma xi_pow_self {N : ℕ} (hN : 0 < N) (m : ℤ) : (xi N m) ^ N = 1 := by
  rw [← xi_mul_nat, xi_def]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
      (m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hN']]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma xi_eq_one_iff {N : ℕ} (hN : 0 < N) (m : ℤ) : xi N m = 1 ↔ (N : ℤ) ∣ m := by
  rw [xi_def, Complex.exp_eq_one_iff]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdiv : (m : ℂ) / (N : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI <| by
      calc (m : ℂ) / (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ) := by ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    exact_mod_cast ((div_eq_iff hN').mp hdiv).trans (mul_comm _ _)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; field_simp [hN']⟩

private lemma xi_eq_of_modEq {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a ≡ b [ZMOD N]) :
    xi N a = xi N b := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  rw [show a = b + (N : ℤ) * (-q) by linarith, xi_add,
    (xi_eq_one_iff hN _).mpr ⟨-q, rfl⟩, mul_one]

private lemma sum_xi_mul_eq_ite {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ n : Fin N, xi N ((n.val : ℤ) * m) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  simp_rw [xi_mul_nat, Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · simp [(xi_eq_one_iff hN m).mpr hdvd]
  · rw [geom_sum_eq ((xi_eq_one_iff hN m).not.mpr hdvd) N, xi_pow_self hN m, sub_self, zero_div]

private noncomputable def periodicLiftC {τ : ℝ} {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hper : Function.Periodic φ τ) : C(AddCircle τ, ℂ) :=
  ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩

private lemma fourierCoeff_periodicLift_eq {τ : ℝ} [hτ : Fact (0 < τ)] {φ : ℝ → ℂ}
    (hcont : Continuous φ) (hper : Function.Periodic φ τ) (m : ℤ) :
    fourierCoeff (⇑(periodicLiftC hcont hper)) m = fourierSeriesCoeff hτ.out φ m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierSeriesCoeff_def, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, smul_eq_mul, one_div]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
  simp only [fourier_coe_apply, sub_zero]
  exact congrArg (_ * ·) (Function.Periodic.lift_coe hper x)

private lemma periodic_eq_sum_fourier_of_supp {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℂ}
    (s : Finset ℤ) (hcont : Continuous φ) (hper : Function.Periodic φ τ)
    (hsupp : ∀ m : ℤ, m ∉ s → fourierSeriesCoeff hτ φ m = 0) (t : ℝ) :
    φ t = ∑ m ∈ s, fourierSeriesCoeff hτ φ m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)) := by
  have : Fact (0 < τ) := ⟨hτ⟩
  let f := periodicLiftC hcont hper
  have hcoeff : ∀ m : ℤ, fourierCoeff (⇑f) m = fourierSeriesCoeff hτ φ m :=
    fourierCoeff_periodicLift_eq hcont hper
  have hsumm : Summable (fourierCoeff (⇑f)) :=
    summable_of_ne_finset_zero (s := s) fun m hm ↦ by rw [hcoeff m, hsupp m hm]
  have heq := (has_pointwise_sum_fourier_series_of_summable hsumm (t : AddCircle τ)).unique <|
    hasSum_sum_of_ne_finset_zero (s := s) fun m hm ↦ by rw [hcoeff m, hsupp m hm, zero_smul]
  change hper.lift (t : AddCircle τ) = _ at heq
  rw [Function.Periodic.lift_coe] at heq
  rw [heq]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul, hcoeff m, fourier_coe_apply]

/-- A continuous, `τ`-periodic bandlimited kernel of bandwidth `L` equals its finite Fourier
sum over `m ∈ [-L, L]`. -/
theorem bandlimited_eq_sum_fourier {τ : ℝ} {hτ : 0 < τ} {φ : ℝ → ℂ} {L : ℕ}
    (hφ : HasBandlimitedFourierSeries hτ φ L) (t : ℝ) :
    φ t = ∑ m ∈ Finset.Icc (-L : ℤ) L, fourierSeriesCoeff hτ φ m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)) := by
  obtain ⟨hcont, hper, hband⟩ := (hasBandlimitedFourierSeries_iff hτ φ L).mp hφ
  refine periodic_eq_sum_fourier_of_supp hτ (Finset.Icc (-L : ℤ) L) hcont hper (fun m hm ↦ ?_) t
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  exact hband m (by rw [lt_abs]; omega)

/-- A continuous, `τ`-periodic one-sided kernel of order `N` equals its finite Fourier sum over
`m ∈ {0, …, N - 1}`. -/
theorem oneSided_eq_sum_fourier {τ : ℝ} {hτ : 0 < τ} {φ : ℝ → ℂ} {N : ℕ}
    (hφ : HasOneSidedFourierSeries hτ φ N) (t : ℝ) :
    φ t = ∑ m ∈ Finset.range N, fourierSeriesCoeff hτ φ (m : ℤ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)) := by
  obtain ⟨hcont, hper, hsupp⟩ := (hasOneSidedFourierSeries_iff hτ φ N).mp hφ
  rw [periodic_eq_sum_fourier_of_supp hτ ((Finset.range N).map Nat.castEmbedding) hcont hper
    (fun m hm ↦ ?_) t, Finset.sum_map]
  · exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · apply hsupp m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hm
    by_contra! hnonneg; exact hm m.toNat (by omega) (by omega)

/-- The DFT of a circular convolution is the pointwise product of the DFTs. -/
theorem dftVec_circConv_eq_mul {N : ℕ} (f g : Fin N → ℂ) (l : Fin N) :
    dftVec (circConv f g) l = dftVec f l * dftVec g l := by
  have hN : 0 < N := l.pos
  have : NeZero N := ⟨hN.ne'⟩
  simp only [dftVec_apply, circConv_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hstep : ∀ u : Fin N,
      (∑ n : Fin N, f (n - u) * g u * xi N (-((n.val : ℤ) * l.val))) =
        (∑ v : Fin N, f v * xi N (-((v.val : ℤ) * l.val))) *
          (g u * xi N (-((u.val : ℤ) * l.val))) := by
    intro u
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun n ↦ ?_
    simp only [Equiv.subRight_apply]
    have hval : (n.val : ℤ) ≡ ((n - u).val : ℤ) + (u.val : ℤ) [ZMOD N] := by
      conv_lhs => rw [← sub_add_cancel n u, Fin.val_add]
      push_cast; exact Int.mod_modEq _ _
    have hmod : -((n.val : ℤ) * l.val) ≡
        -(((n - u).val : ℤ) * l.val) + -((u.val : ℤ) * l.val) [ZMOD N] := by
      simpa [add_mul, neg_add, add_comm] using (hval.mul_right (l.val : ℤ)).neg
    rw [xi_eq_of_modEq hN hmod, xi_add]; ring
  simp_rw [hstep, ← Finset.mul_sum]; rw [Finset.sum_mul]

/-- `vMat N N * wMat N N = 1` for `0 < N`. -/
theorem vMat_mul_wMat {N : ℕ} (hN : 0 < N) : vMat N N * wMat N N = 1 := by
  ext j k
  simp only [Matrix.mul_apply, vMat_apply, wMat_apply, Matrix.one_apply]
  have hmul : ∀ n : Fin N,
      (N : ℂ)⁻¹ * xi N ((j.val : ℤ) * n.val) * xi N (-((n.val : ℤ) * k.val)) =
        (N : ℂ)⁻¹ * xi N ((n.val : ℤ) * ((j.val : ℤ) - k.val)) := fun n ↦ by
    rw [mul_assoc, ← xi_add]; congr 2; ring
  simp_rw [hmul, ← Finset.mul_sum, sum_xi_mul_eq_ite hN ((j.val : ℤ) - k.val)]
  by_cases hjk : j = k
  · subst hjk; simp [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0)]
  · have hndvd : ¬ (N : ℤ) ∣ ((j.val : ℤ) - k.val) := fun hd ↦ hjk <| Fin.ext <| by
      have habs : |(j.val : ℤ) - k.val| < (N : ℤ) := by
        have := j.isLt; have := k.isLt; rw [abs_lt]; omega
      linarith [Int.eq_zero_of_abs_lt_dvd hd habs]
    simp [hjk, hndvd]

/-- `wMat N N * vMat N N = 1` for `0 < N`. -/
theorem wMat_mul_vMat {N : ℕ} (hN : 0 < N) : wMat N N * vMat N N = 1 := by
  have hw : (wMat N N)ᵀ = wMat N N := by ext j k; simp [wMat_apply, mul_comm]
  have hv : (vMat N N)ᵀ = vMat N N := by ext j k; simp [vMat_apply, mul_comm]
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, hw, hv, vMat_mul_wMat hN, Matrix.transpose_one]

/-- Inverse DFT reconstruction: `vMat N N *ᵥ dftVec g = g` for `0 < N`. -/
theorem vMat_mulVec_dftVec {N : ℕ} (hN : 0 < N) (g : Fin N → ℂ) :
    vMat N N *ᵥ dftVec g = g := by
  rw [dftVec_def, Matrix.mulVec_mulVec, vMat_mul_wMat hN, Matrix.one_mulVec]

/-- The DFT operator `dftVec` on `Fin N → ℂ` is injective for `0 < N`. -/
theorem dftVec_inj {N : ℕ} (hN : 0 < N) : Function.Injective (dftVec (N := N)) := fun _ _ h ↦ by
  simpa only [vMat_mulVec_dftVec hN] using congrArg (vMat N N *ᵥ ·) h

/-- DFT diagonalization of a circulant matrix:
`wMat N N * Matrix.circulant f * vMat N N = Matrix.diagonal (dftVec f)` for `0 < N`. -/
theorem circulant_dft_diag {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) :
    wMat N N * Matrix.circulant f * vMat N N = Matrix.diagonal (dftVec f) := by
  ext i j
  have hv : ∀ v : Fin N → ℂ,
      (wMat N N * Matrix.circulant f * vMat N N) *ᵥ v = Matrix.diagonal (dftVec f) *ᵥ v := by
    intro v
    have hd : dftVec (vMat N N *ᵥ v) = v := by
      rw [dftVec_def, Matrix.mulVec_mulVec, wMat_mul_vMat hN, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← circConv_def, ← dftVec_def]
    ext l
    rw [dftVec_circConv_eq_mul, hd, Matrix.mulVec_diagonal]
  have hij := congrFun (hv (Pi.single j 1)) i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hij
  exact hij

private lemma dftVec_fourier_sum {N : ℕ} (hN : 0 < N) {T τ : ℝ} (hT : 0 < T)
    (hτN : τ = (N : ℝ) * T) (s : Finset ℤ) (c : ℤ → ℂ) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, φ t = ∑ m ∈ s, c m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)))
    (l : Fin N) :
    dftVec (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) l =
      ∑ m ∈ s, c m * (if (N : ℤ) ∣ (m - l.val) then (N : ℂ) else 0) := by
  rw [dftVec_apply]
  have hexp : ∀ (m : ℤ) (n : Fin N), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
      (((n.val : ℝ) * T : ℝ) : ℂ) / (τ : ℂ)) = xi N ((n.val : ℤ) * m) := fun m n ↦ by
    rw [xi_def, hτN]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
  simp_rw [hφ, hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : ∀ n : Fin N, c m * xi N ((n.val : ℤ) * m) * xi N (-((n.val : ℤ) * l.val)) =
      c m * xi N ((n.val : ℤ) * (m - l.val)) := fun n ↦ by
    rw [mul_assoc, ← xi_add]; congr 2; ring
  simp_rw [hinner, ← Finset.mul_sum, sum_xi_mul_eq_ite hN (m - l.val)]

/-- Corrected DFT sampling formula (`\eqref{eq:bh}`) for a bandlimited kernel under Nyquist
`2 * L + 1 ≤ N`: the DFT has scaling factor `N` (not `τ`), encodes negative frequencies
`m ∈ [-L, -1]` at indices `N + m`, and vanishes on the guard band `L < l < N - L`. -/
theorem dftVec_bandlimited_eq {N L : ℕ} {T τ : ℝ} {hτ : 0 < τ} {φ : ℝ → ℂ}
    (hN : 0 < N) (hNyq : 2 * L + 1 ≤ N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hφ : HasBandlimitedFourierSeries hτ φ L) (l : Fin N) :
    (l.val ≤ L →
      dftVec (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) l =
        (N : ℂ) * fourierSeriesCoeff hτ φ (l.val : ℤ)) ∧
    (N - L ≤ l.val →
      dftVec (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) l =
        (N : ℂ) * fourierSeriesCoeff hτ φ ((l.val : ℤ) - (N : ℤ))) ∧
    (L < l.val ∧ l.val < N - L →
      dftVec (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) l = 0) := by
  have hdft := dftVec_fourier_sum hN hT hτN (Finset.Icc (-L : ℤ) L)
    (fourierSeriesCoeff hτ φ) φ (bandlimited_eq_sum_fourier hφ) l
  have hl_lt : l.val < N := l.isLt
  have huniq : ∀ m m₀ : ℤ, -↑L ≤ m → m ≤ ↑L → -↑L ≤ m₀ → m₀ ≤ ↑L →
      (N : ℤ) ∣ (m - l.val) → (N : ℤ) ∣ (m₀ - l.val) → m = m₀ := by
    intro m m₀ hm1 hm2 hm01 hm02 hd1 hd2
    have hlt : |m - m₀| < (N : ℤ) := abs_lt.mpr
      ⟨by linarith [hm1, hm02, show 2 * (L : ℤ) + 1 ≤ (N : ℤ) from by exact_mod_cast hNyq],
       by linarith [hm2, hm01, show 2 * (L : ℤ) + 1 ≤ (N : ℤ) from by exact_mod_cast hNyq]⟩
    exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd
      (by rw [show m - m₀ = (m - l.val) - (m₀ - l.val) by ring]; exact dvd_sub hd1 hd2) hlt
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, fun hmid ↦ ?_⟩
  · rw [hdft, Finset.sum_eq_single (l.val : ℤ)]
    · simp [mul_comm]
    · intro m hm hne; rw [Finset.mem_Icc] at hm
      simp [mt (fun hd ↦ huniq m (l.val : ℤ) hm.1 hm.2 (by omega) (by omega) hd (by simp)) hne]
    · intro hmem; exact (hmem (Finset.mem_Icc.mpr (by omega))).elim
  · rw [hdft, Finset.sum_eq_single ((l.val : ℤ) - (N : ℤ))]
    · simp [mul_comm]
    · intro m hm hne; rw [Finset.mem_Icc] at hm
      simp [mt (fun hd ↦ huniq m ((l.val : ℤ) - (N : ℤ)) hm.1 hm.2 (by omega) (by omega)
        hd ⟨-1, by ring⟩) hne]
    · intro hmem; exact (hmem (Finset.mem_Icc.mpr (by omega))).elim
  · rw [hdft, Finset.sum_eq_zero]
    intro m hm; rw [Finset.mem_Icc] at hm
    have hndvd : ¬ ((N : ℤ) ∣ (m - l.val)) := by
      rintro ⟨q, hq⟩
      rcases lt_trichotomy q 0 with hneg | rfl | hpos
      · have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
        omega
      · omega
      · have : (N : ℤ) ≤ (N : ℤ) * q := by nlinarith
        omega
    simp [hndvd]

/-- Exact DFT sampling formula for a one-sided kernel of order `N`. -/
theorem dftVec_oneSided_eq {N : ℕ} {T τ : ℝ} {hτ : 0 < τ} {φ : ℝ → ℂ}
    (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hφ : HasOneSidedFourierSeries hτ φ N) (l : Fin N) :
    dftVec (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) l =
      (N : ℂ) * fourierSeriesCoeff hτ φ (l.val : ℤ) := by
  have hdft := dftVec_fourier_sum hN hT hτN ((Finset.range N).map Nat.castEmbedding)
    (fourierSeriesCoeff hτ φ) φ
    (fun t ↦ by rw [oneSided_eq_sum_fourier hφ t, Finset.sum_map]; rfl) l
  rw [hdft, Finset.sum_eq_single (l.val : ℤ)]
  · simp [mul_comm]
  · intro m hm hne
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply] at hm
    rcases hm with ⟨k, hk, rfl⟩
    have hndvd : ¬ ((N : ℤ) ∣ ((k : ℤ) - l.val)) := fun hd ↦ hne <| by
      have habs : |(k : ℤ) - l.val| < (N : ℤ) := by have := l.isLt; rw [abs_lt]; omega
      linarith [Int.eq_zero_of_abs_lt_dvd hd habs]
    simp [hndvd]
  · intro hmem; exfalso; apply hmem; simp [l.isLt]

/-! ### 2. Literal counterexample and disproof of the unmodulated model -/

private lemma fourierSeriesCoeff_eq_of_eq_sum {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℂ}
    (s : Finset ℤ) (c : ℤ → ℂ) (hcont : Continuous φ) (hper : Function.Periodic φ τ)
    (hsupp : ∀ m : ℤ, m ∉ s → c m = 0)
    (heq : ∀ t : ℝ, φ t = ∑ m ∈ s, c m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ))) :
    fourierSeriesCoeff hτ φ = c := by
  have : Fact (0 < τ) := ⟨hτ⟩
  let f := periodicLiftC hcont hper
  ext m
  rw [← fourierCoeff_periodicLift_eq hcont hper m]
  have hsum : ∀ x : AddCircle τ, HasSum (fun k : ℤ ↦ fourier k x • c k) (f x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      change HasSum (fun k : ℤ ↦ fourier k (t : AddCircle τ) • c k) (φ t)
      have hs : ∑ k ∈ s, fourier k (t : AddCircle τ) • c k = φ t := by
        rw [heq t]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm, fourier_coe_apply]
      rw [← hs]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [hsupp k hk]
  exact congrFun (fourierCoeff_eq_of_hasSum hsum) m

private lemma real_cos_four_eq_exp_sum (t : ℝ) :
    ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / (4 : ℂ)) +
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / (4 : ℂ)) := by
  rw [Complex.ofReal_cos,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / (4 : ℂ) =
        (2 * (Real.pi : ℂ) * (t : ℂ) / 4) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / (4 : ℂ) =
        -(2 * (Real.pi : ℂ) * (t : ℂ) / 4) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

private lemma cos_four_continuous :
    Continuous (fun t : ℝ ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))

private lemma cos_four_periodic :
    Function.Periodic (fun t : ℝ ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)) 4 := fun t ↦ by
  refine congrArg (fun x : ℝ ↦ (x : ℂ)) ?_
  rw [show 2 * Real.pi * (t + 4) / 4 = 2 * Real.pi * t / 4 + 2 * Real.pi by ring]
  exact Real.cos_periodic _

private lemma cos_four_fourierCoeff (h4 : (0 : ℝ) < 4) :
    fourierSeriesCoeff h4 (fun t ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)) =
      fun m : ℤ ↦ if m = 1 ∨ m = -1 then (1 / 2 : ℂ) else 0 := by
  let c : ℤ → ℂ := fun m ↦ if m = 1 ∨ m = -1 then (1 / 2 : ℂ) else 0
  refine fourierSeriesCoeff_eq_of_eq_sum h4 {1, -1} c cos_four_continuous cos_four_periodic
    (fun m hm ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                   simp [c, hm.1, hm.2])
    (fun t ↦ by rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
                have h1 : c 1 = 1 / 2 := by simp [c]
                have h2 : c (-1) = 1 / 2 := by simp [c]
                rw [h1, h2, Complex.ofReal_ofNat]
                exact real_cos_four_eq_exp_sum t)

private lemma cos_kernel_bandlimited :
    let hτ : 0 < (4 : ℝ) := by norm_num
    HasBandlimitedFourierSeries hτ (fun t ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)) 1 := by
  intro hτ
  rw [hasBandlimitedFourierSeries_iff]
  refine ⟨cos_four_continuous, cos_four_periodic, fun m hm ↦ ?_⟩
  rw [cos_four_fourierCoeff hτ]; rw [lt_abs] at hm
  have hne : m ≠ 1 ∧ m ≠ -1 := by omega
  simp [hne.1, hne.2]

private lemma pronyNode_four_ne_zero {K : ℕ} (τs : Fin K → ℝ)
    (ht : ∀ k : Fin K, τs k = 1 / 2 ∨ τs k = 3 / 2) :
    ∀ (k : Fin K) (n : Fin 4), 1 - pronyNodes 4 τs k * xi 4 n.val ≠ 0 := by
  intro k n h0
  have hpow : (pronyNodes 4 τs k) ^ 4 = -1 := by
    rw [pronyNodes_apply, ← Complex.exp_nat_mul]
    rcases ht k with h | h <;> rw [h]
    · push_cast
      rw [show (4 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) / 4) =
          -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    · push_cast
      rw [show (4 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (3 / 2 : ℂ) / 4) =
          ((-3 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
      norm_num
  have hmul1 : pronyNodes 4 τs k * xi 4 n.val = 1 := (sub_eq_zero.mp h0).symm
  have hpow4 : (pronyNodes 4 τs k * xi 4 n.val) ^ 4 = -1 := by
    rw [mul_pow, xi_pow_self (by norm_num), mul_one, hpow]
  rw [hmul1, one_pow] at hpow4
  norm_num at hpow4

private lemma geom_div_one_sub_mul_xi {N : ℕ} (hN : 0 < N) (u : ℂ) (n : Fin N)
    (hden : 1 - u * xi N n.val ≠ 0) :
    (1 - u ^ N) / (1 - u * xi N n.val) =
      ∑ j ∈ Finset.range N, u ^ j * xi N ((n.val : ℤ) * j) := by
  have hne : u * xi N n.val ≠ 1 := fun h ↦ hden (by rw [h, sub_self])
  have hpow : (u * xi N n.val) ^ N = u ^ N := by rw [mul_pow, xi_pow_self hN, mul_one]
  calc (1 - u ^ N) / (1 - u * xi N n.val)
      = (u ^ N - 1) / (u * xi N n.val - 1) := by rw [← neg_div_neg_eq]; ring
    _ = ((u * xi N n.val) ^ N - 1) / (u * xi N n.val - 1) := by rw [hpow]
    _ = ∑ j ∈ Finset.range N, (u * xi N n.val) ^ j := (geom_sum_eq hne N).symm
    _ = ∑ j ∈ Finset.range N, u ^ j * xi N ((n.val : ℤ) * j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ← xi_mul_nat, mul_comm (j : ℤ) n.val]

/-! ### 3. Sharp repairs of the sparse signal model and rational DFT -/

private lemma modulatedRationalSpikeModel_zero {K N : ℕ} (Γ u : Fin K → ℂ) :
    modulatedRationalSpikeModel N 0 Γ u = rationalSpikeModel N Γ u := by
  ext n; rw [modulatedRationalSpikeModel_def, rationalSpikeModel_def]; simp

private lemma dftVec_modulatedRationalSpikeModel {K N : ℕ} (hN : 0 < N) (M : ℤ)
    (Γ u : Fin K → ℂ) (hu : ∀ k : Fin K, u k ≠ 0)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - u k * xi N n.val ≠ 0) (l : Fin N) :
    dftVec (modulatedRationalSpikeModel N M Γ u) l =
      ∑ m ∈ Finset.Icc (-M) ((N : ℤ) - 1 - M),
        if (N : ℤ) ∣ (m - l.val) then ∑ k : Fin K, Γ k * u k ^ m else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmod : ∀ n : Fin N, modulatedRationalSpikeModel N M Γ u n =
      (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc (-M) ((N : ℤ) - 1 - M),
        (∑ k : Fin K, Γ k * u k ^ m) * xi N ((n.val : ℤ) * m) := fun n ↦ by
    rw [modulatedRationalSpikeModel_def, mul_left_comm]; congr 1
    have hk_eq : ∀ k : Fin K, xi N (-M * (n.val : ℤ)) *
        (Γ k * u k ^ (-M) * (1 - u k ^ N) / (1 - u k * xi N n.val)) =
        ∑ j ∈ Finset.range N, Γ k * u k ^ ((j : ℤ) - M) * xi N ((n.val : ℤ) * ((j : ℤ) - M)) :=
      fun k ↦ by
        rw [mul_div_assoc, geom_div_one_sub_mul_xi hN (u k) n (hden k n),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hu_pow : u k ^ (-M) * u k ^ j = u k ^ ((j : ℤ) - M) := by
          rw [← zpow_natCast (u k) j, ← zpow_add₀ (hu k)]
          congr 1; ring
        have hxi_pow : xi N (-M * (n.val : ℤ)) * xi N ((n.val : ℤ) * j) =
            xi N ((n.val : ℤ) * ((j : ℤ) - M)) := by
          rw [← xi_add]; congr 1; ring
        calc xi N (-M * (n.val : ℤ)) *
              (Γ k * u k ^ (-M) * (u k ^ j * xi N ((n.val : ℤ) * j)))
            = Γ k * (u k ^ (-M) * u k ^ j) *
                (xi N (-M * (n.val : ℤ)) * xi N ((n.val : ℤ) * j)) := by ring
          _ = Γ k * u k ^ ((j : ℤ) - M) * xi N ((n.val : ℤ) * ((j : ℤ) - M)) := by
              rw [hu_pow, hxi_pow]
    rw [Finset.mul_sum]; simp_rw [hk_eq]; rw [Finset.sum_comm]
    have hsum_j : (∑ j ∈ Finset.range N, ∑ k : Fin K,
        Γ k * u k ^ ((j : ℤ) - M) * xi N ((n.val : ℤ) * ((j : ℤ) - M))) =
        ∑ j ∈ Finset.range N, (∑ k : Fin K, Γ k * u k ^ ((j : ℤ) - M)) *
          xi N ((n.val : ℤ) * ((j : ℤ) - M)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    rw [hsum_j]
    exact Finset.sum_bij (fun j _ ↦ (j : ℤ) - M)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun _ _ _ _ heq ↦ by omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm
                     exact ⟨(m + M).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [dftVec_apply]; simp_rw [hmod, mul_assoc (N : ℂ)⁻¹]; rw [← Finset.mul_sum]
  have hswap : ∀ n : Fin N,
      (∑ m ∈ Finset.Icc (-M) ((N : ℤ) - 1 - M),
        (∑ k : Fin K, Γ k * u k ^ m) * xi N ((n.val : ℤ) * m)) * xi N (-((n.val : ℤ) * l.val)) =
      ∑ m ∈ Finset.Icc (-M) ((N : ℤ) - 1 - M),
        (∑ k : Fin K, Γ k * u k ^ m) * xi N ((n.val : ℤ) * m) * xi N (-((n.val : ℤ) * l.val)) :=
    fun n ↦ Finset.sum_mul _ _ _
  simp_rw [hswap]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : (∑ n : Fin N, (∑ k : Fin K, Γ k * u k ^ m) * xi N ((n.val : ℤ) * m) *
      xi N (-((n.val : ℤ) * l.val))) =
      (∑ k : Fin K, Γ k * u k ^ m) * ∑ n : Fin N, xi N ((n.val : ℤ) * (m - l.val)) := by
    rw [Finset.mul_sum (f := fun n : Fin N ↦ xi N ((n.val : ℤ) * (m - l.val)))]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_assoc _ (xi N _) _, ← xi_add]; congr 2; ring
  rw [hinner, sum_xi_mul_eq_ite hN (m - l.val)]
  split_ifs
  · rw [← mul_assoc, mul_comm (N : ℂ)⁻¹ (∑ k : Fin K, Γ k * u k ^ m), mul_assoc,
      inv_mul_cancel₀ hN', mul_one]
  · ring

private lemma dftVec_rationalSpikeModel {K N : ℕ} (hN : 0 < N) (Γ u : Fin K → ℂ)
    (hu : ∀ k : Fin K, u k ≠ 0)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - u k * xi N n.val ≠ 0) (l : Fin N) :
    dftVec (rationalSpikeModel N Γ u) l = ∑ k : Fin K, Γ k * u k ^ l.val := by
  rw [← modulatedRationalSpikeModel_zero, dftVec_modulatedRationalSpikeModel hN 0 Γ u hu hden l]
  rw [Finset.sum_eq_single (l.val : ℤ)]
  · simp [zpow_natCast]
  · intro m hm hne; rw [Finset.mem_Icc] at hm
    have hndvd : ¬ (N : ℤ) ∣ (m - l.val) := fun hd ↦ hne <| by
      have habs : |m - l.val| < (N : ℤ) := by have := l.isLt; rw [abs_lt]; omega
      linarith [Int.eq_zero_of_abs_lt_dvd hd habs]
    simp [hndvd]
  · intro hmem; exact (hmem (Finset.mem_Icc.mpr (by have := l.isLt; omega))).elim

/-- Exact index-`0` evaluation of the cosine counterexample: `tofSampleVec` gives the real value
`cos (π / 4)` while `circConv φ d` gives the purely imaginary value `-i * sin (π / 4)`. -/
theorem prop_signal_model_counterexample_at_zero :
    let N : ℕ := 4
    let T : ℝ := 1
    let τ : ℝ := 4
    let Γ : Fin 1 → ℂ := ![1]
    let τs : Fin 1 → ℝ := ![1 / 2]
    let φ : ℝ → ℂ := fun t ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)
    tofSampleVec N Γ τs φ T 0 = (Real.cos (Real.pi / 4) : ℂ) ∧
      circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
        (rationalSpikeModel N Γ (pronyNodes τ τs)) 0 =
        -Complex.I * (Real.sin (Real.pi / 4) : ℂ) := by
  intro N T τ Γ τs φ
  have hτ : 0 < τ := by norm_num
  have hN : 0 < N := by norm_num
  have hden : ∀ (k : Fin 1) (n : Fin 4), 1 - pronyNodes τ τs k * xi N n.val ≠ 0 :=
    pronyNode_four_ne_zero τs fun k ↦
      Or.inl (by have hk : k = 0 := Fin.ext (by omega); subst hk; rfl)
  refine ⟨?_, ?_⟩
  · rw [tofSampleVec_apply, Fin.sum_univ_one]
    have hG : Γ 0 = 1 := rfl
    have ht : τs 0 = 1 / 2 := rfl
    rw [hG, ht]; dsimp [φ]
    simp only [Nat.cast_zero, zero_mul, zero_sub, one_mul]
    congr 1; rw [show 2 * Real.pi * -(1 / 2 : ℝ) / 4 = -(Real.pi / 4) by ring, Real.cos_neg]
  · let f : Fin N → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
    let d : Fin N → ℂ := rationalSpikeModel N Γ (pronyNodes τ τs)
    change circConv f d 0 = -Complex.I * (Real.sin (Real.pi / 4) : ℂ)
    rw [← vMat_mulVec_dftVec hN (circConv f d)]
    simp only [Matrix.mulVec, dotProduct, vMat_apply, Fin.val_zero, Nat.cast_zero, zero_mul,
      xi_zero, mul_one, dftVec_circConv_eq_mul]
    have hcoeff := congrFun (cos_four_fourierCoeff hτ)
    have hdft_f := fun l : Fin N ↦ dftVec_bandlimited_eq hN (by norm_num)
      (by norm_num : (0 : ℝ) < T) (by norm_num : τ = (N : ℝ) * T) cos_kernel_bandlimited l
    have hdft_d := fun l : Fin N ↦ dftVec_rationalSpikeModel hN Γ (pronyNodes τ τs)
      (fun k ↦ by rw [pronyNodes_apply]; exact Complex.exp_ne_zero _) hden l
    rw [Fin.sum_univ_four]
    have hf0 : dftVec f 0 = 0 := by rw [(hdft_f 0).1 (by norm_num), hcoeff]; norm_num
    have hf1 : dftVec f 1 = 2 := by rw [(hdft_f 1).1 (by norm_num), hcoeff]; norm_num
    have hf2 : dftVec f 2 = 0 := by rw [(hdft_f 2).2.2 (by norm_num)]
    have hf3 : dftVec f 3 = 2 := by rw [(hdft_f 3).2.1 (by norm_num), hcoeff]; norm_num
    rw [hf0, hf1, hf2, hf3, hdft_d 1, hdft_d 3]
    simp only [Fin.sum_univ_one, Fin.val_one, pow_one, zero_mul, mul_zero, add_zero, zero_add]
    have hval3 : ((3 : Fin 4).val : ℕ) = 3 := rfl
    have ht : τs 0 = 1 / 2 := rfl
    rw [hval3, pronyNodes_apply, ht]
    have hu1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) / (τ : ℂ)) =
        (Real.cos (Real.pi / 4) : ℂ) - Complex.I * (Real.sin (Real.pi / 4) : ℂ) := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) / (τ : ℂ) =
          ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by dsimp [τ]; push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hu3 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) / (τ : ℂ)) ^ 3 =
        -(Real.cos (Real.pi / 4) : ℂ) - Complex.I * (Real.sin (Real.pi / 4) : ℂ) := by
      rw [← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) / (τ : ℂ)) =
            ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I by dsimp [τ]; push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast; ring
    rw [hu3, hu1]
    have hG : Γ 0 = 1 := rfl
    rw [hG]; dsimp [N]; norm_num; ring

/-- Concrete counterexample showing that `\eqref{eq:circ model}` fails for real bandlimited
kernels at Nyquist sampling (`N = 4, L = 1, T = 1, τ = 4, K = 1`). -/
theorem prop_signal_model_counterexample :
    let N : ℕ := 4
    let L : ℕ := 1
    let T : ℝ := 1
    let τ : ℝ := 4
    let hτ : 0 < τ := by norm_num
    let Γ : Fin 1 → ℂ := ![1]
    let τs : Fin 1 → ℝ := ![1 / 2]
    let φ : ℝ → ℂ := fun t ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)
    HasBandlimitedFourierSeries hτ φ L ∧
      2 * L + 1 ≤ N ∧
      (∀ (k : Fin 1) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) ∧
      tofSampleVec N Γ τs φ T ≠
        circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
          (rationalSpikeModel N Γ (pronyNodes τ τs)) := by
  intro N L T τ hτ Γ τs φ
  have hden : ∀ (k : Fin 1) (n : Fin 4), 1 - pronyNodes τ τs k * xi N n.val ≠ 0 :=
    pronyNode_four_ne_zero τs fun k ↦
      Or.inl (by have hk : k = 0 := Fin.ext (by omega); subst hk; rfl)
  refine ⟨cos_kernel_bandlimited, by norm_num, hden, fun heq ↦ ?_⟩
  obtain ⟨hlhs, hrhs⟩ := prop_signal_model_counterexample_at_zero
  have h0 := congrFun heq 0
  rw [hlhs, hrhs] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.ofReal_im, Complex.neg_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re] at him
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  linarith

/-- Literal disproof of the unmodulated rational spike model for bandlimited kernels: even under
smoothness (`C^∞`), real-valuedness, Nyquist sampling `2 * L + 1 ≤ N`, `τ = N * T`, delays in
`[0, τ)`, positive real reflectivities, and nonvanishing Prony denominators, the unmodulated
identity fails. -/
theorem not_prop_signal_model :
    ¬ (∀ {K N L : ℕ} {T τ : ℝ} (hτ : 0 < τ) (_hK : 0 < K) (_hN : 0 < N)
      (_hNyq : 2 * L + 1 ≤ N) (_hT : 0 < T) (_hτN : τ = (N : ℝ) * T)
      (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ),
      (∀ k, τs k ∈ Set.Ico 0 τ) →
      (∀ k, 0 < (Γ k).re ∧ (Γ k).im = 0) →
      ContDiff ℝ ∞ φ →
      (∀ t, (φ t).im = 0) →
      HasBandlimitedFourierSeries hτ φ L →
      (∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) →
      tofSampleVec N Γ τs φ T =
        circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
          (rationalSpikeModel N Γ (pronyNodes τ τs))) := by
  intro hall
  obtain ⟨hband, hNyq, hden, hne⟩ := prop_signal_model_counterexample
  let τs : Fin 1 → ℝ := ![1 / 2]
  let Γ : Fin 1 → ℂ := ![1]
  let φ : ℝ → ℂ := fun t ↦ ((Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)
  have hsmooth : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (by fun_prop))
  exact hne (hall (K := 1) (N := 4) (L := 1) (T := 1) (τ := 4) (by norm_num) (by norm_num)
    (by norm_num) hNyq (by norm_num) (by norm_num) Γ τs φ
    (fun k ↦ by fin_cases k; simp [τs]; norm_num)
    (fun k ↦ by fin_cases k; simp [Γ]) hsmooth (fun t ↦ rfl) hband hden)

private lemma dftVec_tofSampleVec_eq_of_supp {K N : ℕ} (hN : 0 < N) {T τ : ℝ} (hT : 0 < T)
    (hτN : τ = (N : ℝ) * T) (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (s : Finset ℤ)
    (c : ℤ → ℂ) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, φ t = ∑ m ∈ s, c m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)))
    (l : Fin N) :
    dftVec (tofSampleVec N Γ τs φ T) l =
      ∑ m ∈ s, c m * (∑ k : Fin K, Γ k * (pronyNodes τ τs k) ^ m) *
        if (N : ℤ) ∣ (m - l.val) then (N : ℂ) else 0 := by
  have hsample : ∀ n : Fin N, tofSampleVec N Γ τs φ T n =
      ∑ m ∈ s, (c m * ∑ k : Fin K, Γ k * (pronyNodes τ τs k) ^ m) *
        xi N ((n.val : ℤ) * m) := fun n ↦ by
    rw [tofSampleVec_apply]
    have hφk : ∀ k : Fin K, Γ k * φ ((n.val : ℝ) * T - τs k) =
        ∑ m ∈ s, (c m * (Γ k * (pronyNodes τ τs k) ^ m)) * xi N ((n.val : ℤ) * m) := fun k ↦ by
      rw [hφ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((((n.val : ℝ) * T - τs k : ℝ) : ℂ)) / (τ : ℂ)) =
          (pronyNodes τ τs k) ^ m * xi N ((n.val : ℤ) * m) := by
        rw [pronyNodes_apply, xi_def, ← Complex.exp_int_mul, ← Complex.exp_add, hτN]
        congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT.ne']; ring
      rw [hexp]; ring
    simp_rw [hφk]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [dftVec_apply]
  have hswap : ∀ n : Fin N,
      tofSampleVec N Γ τs φ T n * xi N (-((n.val : ℤ) * l.val)) =
        ∑ m ∈ s, (c m * ∑ k : Fin K, Γ k * (pronyNodes τ τs k) ^ m) *
          xi N ((n.val : ℤ) * m) * xi N (-((n.val : ℤ) * l.val)) := fun n ↦ by
    rw [hsample n, Finset.sum_mul]
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : (∑ n : Fin N, c m * (∑ k : Fin K, Γ k * (pronyNodes τ τs k) ^ m) *
      xi N ((n.val : ℤ) * m) * xi N (-((n.val : ℤ) * l.val))) =
      c m * (∑ k : Fin K, Γ k * (pronyNodes τ τs k) ^ m) *
        ∑ n : Fin N, xi N ((n.val : ℤ) * (m - l.val)) := by
    rw [Finset.mul_sum (f := fun n : Fin N ↦ xi N ((n.val : ℤ) * (m - l.val)))]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_assoc _ (xi N _) _, ← xi_add]; congr 2; ring
  rw [hinner, sum_xi_mul_eq_ite hN (m - l.val)]

private lemma signal_model_of_supp_Icc {K N : ℕ} {T τ : ℝ} (hτ : 0 < τ)
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ} {M : ℤ}
    (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hcont : Continuous φ) (hper : Function.Periodic φ τ)
    (hsupp : ∀ m : ℤ, m ∉ Finset.Icc (-M) ((N : ℤ) - 1 - M) → fourierSeriesCoeff hτ φ m = 0)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) :
    tofSampleVec N Γ τs φ T =
      circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
        (modulatedRationalSpikeModel N M Γ (pronyNodes τ τs)) := by
  let S := Finset.Icc (-M) ((N : ℤ) - 1 - M)
  have hφ : ∀ t : ℝ, φ t = ∑ m ∈ S, fourierSeriesCoeff hτ φ m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)) :=
    periodic_eq_sum_fourier_of_supp hτ S hcont hper hsupp
  have hu : ∀ k : Fin K, pronyNodes τ τs k ≠ 0 := fun k ↦ by
    rw [pronyNodes_apply]; exact Complex.exp_ne_zero _
  apply dftVec_inj hN; ext l
  rw [dftVec_circConv_eq_mul,
    dftVec_tofSampleVec_eq_of_supp hN hT hτN Γ τs S (fourierSeriesCoeff hτ φ) φ hφ l,
    dftVec_fourier_sum hN hT hτN S (fourierSeriesCoeff hτ φ) φ hφ l,
    dftVec_modulatedRationalSpikeModel hN M Γ (pronyNodes τ τs) hu hden l]
  let m₀ : ℤ := ((l.val : ℤ) + M) % (N : ℤ) - M
  have hm₀_mem : m₀ ∈ S := by
    rw [Finset.mem_Icc]
    have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have h1 := Int.emod_nonneg ((l.val : ℤ) + M) hpos.ne'
    have h2 := Int.emod_lt_of_pos ((l.val : ℤ) + M) hpos
    omega
  have hm₀_dvd : (N : ℤ) ∣ (m₀ - l.val) := ⟨-(((l.val : ℤ) + M) / (N : ℤ)), by
    have hdiv := Int.emod_add_mul_ediv ((l.val : ℤ) + M) (N : ℤ); dsimp [m₀]; linarith⟩
  have huniq : ∀ m ∈ S, (N : ℤ) ∣ (m - l.val) → m = m₀ := fun m hm hd ↦ by
    rw [Finset.mem_Icc] at hm
    have hm₀_icc := Finset.mem_Icc.mp hm₀_mem
    have habs : |m - m₀| < (N : ℤ) := by rw [abs_lt]; omega
    exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd
      (by rw [show m - m₀ = (m - l.val) - (m₀ - l.val) by ring]; exact dvd_sub hd hm₀_dvd) habs
  rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [mt (huniq m hm) hne])
      (fun hm ↦ (hm hm₀_mem).elim),
    Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [mt (huniq m hm) hne])
      (fun hm ↦ (hm hm₀_mem).elim),
    Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [mt (huniq m hm) hne])
      (fun hm ↦ (hm hm₀_mem).elim)]
  simp only [hm₀_dvd, ↓reduceIte]; ring

/-- Sharp Repair 2A of the sparse signal model: for a one-sided Fourier spectrum supported on
`{0, …, N - 1}`, the unmodulated rational spike model holds verbatim. -/
theorem signal_model_one_sided_eq {K N : ℕ} {T τ : ℝ} {hτ : 0 < τ}
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ}
    (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hφ : HasOneSidedFourierSeries hτ φ N)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) :
    tofSampleVec N Γ τs φ T =
      circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
        (rationalSpikeModel N Γ (pronyNodes τ τs)) := by
  obtain ⟨hcont, hper, hsupp⟩ := (hasOneSidedFourierSeries_iff hτ φ N).mp hφ
  rw [← modulatedRationalSpikeModel_zero]
  refine signal_model_of_supp_Icc hτ hN hT hτN hcont hper (fun m hm ↦ ?_) hden
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  exact hsupp m (by omega)

/-- Sharp Repair 2B of the sparse signal model: for a bandlimited kernel of bandwidth `L` under
a symmetric DFT window `{-M, …, N - 1 - M}` covering `[-L, L]` (which implies Nyquist
`2 * L + 1 ≤ N`), shifting the rational spike model yields an exact identity. -/
theorem signal_model_nyquist_modulated_eq {K N L : ℕ} {T τ : ℝ} {hτ : 0 < τ}
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ} (M : ℤ)
    (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hφ : HasBandlimitedFourierSeries hτ φ L)
    (hM : (L : ℤ) ≤ M ∧ (L : ℤ) ≤ (N : ℤ) - 1 - M)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) :
    tofSampleVec N Γ τs φ T =
      circConv (fun n : Fin N ↦ φ ((n.val : ℝ) * T))
        (modulatedRationalSpikeModel N M Γ (pronyNodes τ τs)) := by
  obtain ⟨hcont, hper, hband⟩ := (hasBandlimitedFourierSeries_iff hτ φ L).mp hφ
  refine signal_model_of_supp_Icc hτ hN hT hτN hcont hper (fun m hm ↦ ?_) hden
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  exact hband m (by rw [lt_abs]; omega)

/-! ### 4. Rational partial-fraction identities, filter degrees/roots, and non-vacuity witness -/

/-- Partial-fraction identity for the unmodulated rational spike model at every DFT point
`xi N n.val` where all denominators `1 - u k * xi N n.val` are nonzero. -/
theorem rationalSpikeModel_eq_eval_div {K N : ℕ} (Γ u : Fin K → ℂ) (n : Fin N)
    (hden : ∀ k : Fin K, 1 - u k * xi N n.val ≠ 0) :
    rationalSpikeModel N Γ u n =
      (pPolyOfNodes N Γ u).eval (xi N n.val) / (qPolyOfNodes u).eval (xi N n.val) := by
  let z := xi N n.val
  have hden_z : ∀ k : Fin K, 1 - u k * z ≠ 0 := hden
  have hq : (qPolyOfNodes u).eval z = ∏ k : Fin K, (1 - u k * z) := by
    rw [qPolyOfNodes_def, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by simp
  have hq_ne : (qPolyOfNodes u).eval z ≠ 0 := by
    rw [hq, Finset.prod_ne_zero_iff]; exact fun k _ ↦ hden_z k
  have hp : (pPolyOfNodes N Γ u).eval z = (N : ℂ)⁻¹ * ∑ k : Fin K,
      Γ k * (1 - u k ^ N) * ∏ j ∈ Finset.univ.erase k, (1 - u j * z) := by
    rw [pPolyOfNodes_def, Polynomial.eval_smul, smul_eq_mul]; congr 1
    change Polynomial.evalRingHom z _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.eval_prod]
  rw [rationalSpikeModel_def, eq_div_iff hq_ne, hp, mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [z]
  rw [hq, div_mul_eq_mul_div, mul_div_assoc,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - u j * z) (Finset.mem_univ k),
    mul_div_cancel_left₀ _ (hden_z k)]

/-- Partial-fraction identity for the frequency-centered rational spike model. -/
theorem modulatedRationalSpikeModel_eq_eval_div {K N : ℕ} (M : ℤ) (Γ u : Fin K → ℂ)
    (n : Fin N) (hden : ∀ k : Fin K, 1 - u k * xi N n.val ≠ 0) :
    xi N (M * (n.val : ℤ)) * modulatedRationalSpikeModel N M Γ u n =
      (pPolyOfNodes N (fun k ↦ Γ k * u k ^ (-M)) u).eval (xi N n.val) /
        (qPolyOfNodes u).eval (xi N n.val) := by
  have hmod : xi N (M * (n.val : ℤ)) * modulatedRationalSpikeModel N M Γ u n =
      rationalSpikeModel N (fun k ↦ Γ k * u k ^ (-M)) u n := by
    rw [modulatedRationalSpikeModel_def, rationalSpikeModel_def, ← mul_assoc, ← xi_add,
      show M * (n.val : ℤ) + -M * (n.val : ℤ) = 0 by ring, xi_zero, one_mul]
  rw [hmod]
  exact rationalSpikeModel_eq_eval_div (fun k ↦ Γ k * u k ^ (-M)) u n hden

/-- Degree bound for the numerator polynomial `pPolyOfNodes`: `natDegree ≤ K - 1`. -/
theorem natDegree_pPolyOfNodes_le {K : ℕ} (N : ℕ) (Γ u : Fin K → ℂ) :
    (pPolyOfNodes N Γ u).natDegree ≤ K - 1 := by
  rw [pPolyOfNodes_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hle : ∀ j ∈ Finset.univ.erase k,
      (1 - Polynomial.C (u j) * Polynomial.X).natDegree ≤ 1 := fun j _ ↦ by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  exact (Finset.sum_le_sum hle).trans (by simp)

/-- Degree bound for the denominator polynomial `qPolyOfNodes`: `natDegree ≤ K`. -/
theorem natDegree_qPolyOfNodes_le {K : ℕ} (u : Fin K → ℂ) :
    (qPolyOfNodes u).natDegree ≤ K := by
  rw [qPolyOfNodes_def]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      (1 - Polynomial.C (u k) * Polynomial.X).natDegree ≤ 1 := fun k _ ↦ by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  exact (Finset.sum_le_sum hle).trans (by simp)

/-- Each reciprocal node `(u k)⁻¹` (when `u k ≠ 0`) is a root of `qPolyOfNodes u`. -/
theorem isRoot_qPolyOfNodes_inv {K : ℕ} {u : Fin K → ℂ} {k : Fin K} (huk : u k ≠ 0) :
    (qPolyOfNodes u).IsRoot (u k)⁻¹ := by
  rw [Polynomial.IsRoot, qPolyOfNodes_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [huk])

/-- Complete characterization of the roots of `qPolyOfNodes u` when all nodes are nonzero. -/
theorem isRoot_qPolyOfNodes_iff {K : ℕ} {u : Fin K → ℂ} (hu : ∀ k : Fin K, u k ≠ 0) (z : ℂ) :
    (qPolyOfNodes u).IsRoot z ↔ ∃ k : Fin K, z = (u k)⁻¹ := by
  rw [Polynomial.IsRoot, qPolyOfNodes_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at hk
    exact ⟨k, eq_inv_of_mul_eq_one_right hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, by simp [hu k]⟩

/-- Equivalence between `qPolyOfNodes` evaluated at `z⁻¹` and the Laurent Prony filter
`pronyFilterEval`. -/
theorem qPolyOfNodes_eval_inv_eq_pronyFilterEval {K : ℕ} (u : Fin K → ℂ)
    {h : Fin (K + 1) → ℂ} (hh : ∀ l : Fin (K + 1), h l = (qPolyOfNodes u).coeff l.val)
    (z : ℂ) :
    (qPolyOfNodes u).eval z⁻¹ = pronyFilterEval h z := by
  have hlt : (qPolyOfNodes u).natDegree < K + 1 := Nat.lt_succ_of_le (natDegree_qPolyOfNodes_le u)
  rw [Polynomial.eval_eq_sum_range' hlt z⁻¹, pronyFilterEval_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hh l, inv_pow, zpow_neg, zpow_natCast]

/-- Coefficient equality between `qPolyOfNodes u` and `pronyFilterCoeffs u` (`SBD.tex:513`). -/
theorem qPolyOfNodes_coeff_eq_pronyFilterCoeffs {K : ℕ} (u : Fin K → ℂ) (l : Fin (K + 1)) :
    (qPolyOfNodes u).coeff l.val = pronyFilterCoeffs u l := by
  let q : ℂ[X] :=
    ∑ j : Fin (K + 1), Polynomial.C (pronyFilterCoeffs u j) * Polynomial.X ^ j.val
  have heval : ∀ w : ℂ, (qPolyOfNodes u).eval w = q.eval w := by
    intro w
    have hq_eval : q.eval w = ∑ j : Fin (K + 1), pronyFilterCoeffs u j * w ^ j.val := by
      change Polynomial.evalRingHom w q = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hq_eval]
    by_cases hw : w = 0
    · subst hw
      rw [qPolyOfNodes_def, Polynomial.eval_prod,
        Finset.prod_eq_one (fun k _ ↦ by simp), Fin.sum_univ_succ]
      simp
    · have hprod := pronyFilterEval_eq_prod u (inv_ne_zero hw)
      rw [pronyFilterEval_def] at hprod
      have hq_prod : (qPolyOfNodes u).eval w = ∏ k : Fin K, (1 - u k * w) := by
        rw [qPolyOfNodes_def, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun k _ ↦ by simp
      rw [hq_prod]
      simpa [zpow_neg, zpow_natCast, inv_pow, inv_inv] using hprod.symm
  have hpoly : qPolyOfNodes u = q := Polynomial.funext heval
  rw [hpoly]
  dsimp [q]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj; exact ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.symm) hj)
  · intro hl; exact (hl (Finset.mem_univ l)).elim

/-- Direct Laurent filter correspondence `Q_r(z⁻¹) = H_r(z)` (`SBD.tex:513`) linking
`qPolyOfNodes u` with `pronyFilterCoeffs u` for all `z : ℂ`. -/
theorem qPolyOfNodes_eval_inv_eq_pronyFilterEval_coeffs {K : ℕ} (u : Fin K → ℂ) (z : ℂ) :
    (qPolyOfNodes u).eval z⁻¹ = pronyFilterEval (pronyFilterCoeffs u) z :=
  qPolyOfNodes_eval_inv_eq_pronyFilterEval u
    (fun l ↦ (qPolyOfNodes_coeff_eq_pronyFilterCoeffs u l).symm) z

/-- Genuine real `K = 2, L = 1, N = 4` off-grid witness jointly satisfying every hypothesis of
`signal_model_nyquist_modulated_eq`, with positive real amplitudes, real-valued bandlimited kernel,
distinct off-grid delays in `(0, τ)`, and nonzero signal. -/
theorem signal_model_real_nonvacuous :
    ∃ (T τ : ℝ) (hτ : 0 < τ) (Γ : Fin 2 → ℂ) (τs : Fin 2 → ℝ) (φ : ℝ → ℂ) (M : ℤ),
      0 < T ∧ τ = (4 : ℝ) * T ∧ 2 * 1 + 1 ≤ 4 ∧
      HasBandlimitedFourierSeries hτ φ 1 ∧
      ((1 : ℤ) ≤ M ∧ (1 : ℤ) ≤ (4 : ℤ) - 1 - M) ∧
      (∀ (k : Fin 2) (n : Fin 4), 1 - pronyNodes τ τs k * xi 4 n.val ≠ 0) ∧
      (∀ k, τs k ∈ Set.Ioo 0 τ) ∧
      Function.Injective τs ∧
      (∀ k, ∀ m : ℤ, τs k ≠ (m : ℝ) * T) ∧
      (∀ k, 0 < (Γ k).re ∧ (Γ k).im = 0) ∧
      (∀ t, (φ t).im = 0) ∧
      tofSampleVec 4 Γ τs φ T =
        circConv (fun n : Fin 4 ↦ φ ((n.val : ℝ) * T))
          (modulatedRationalSpikeModel 4 M Γ (pronyNodes τ τs)) ∧
      tofSampleVec 4 Γ τs φ T ≠ 0 := by
  let T : ℝ := 1
  let τ : ℝ := 4
  let hτ : 0 < τ := by norm_num
  let Γ : Fin 2 → ℂ := ![1, 2]
  let τs : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  let φ : ℝ → ℂ := fun t ↦ ((1 + Real.cos (2 * Real.pi * t / 4) : ℝ) : ℂ)
  let M : ℤ := 1
  have hcont : Continuous φ := Complex.continuous_ofReal.comp
    (continuous_const.add (Real.continuous_cos.comp (by fun_prop)))
  have hper : Function.Periodic φ τ := fun t ↦ by
    dsimp [φ, τ]; congr 2
    rw [show 2 * Real.pi * (t + 4) / 4 = 2 * Real.pi * t / 4 + 2 * Real.pi by ring]
    exact Real.cos_periodic _
  let c : ℤ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 ∨ m = -1 then (1 / 2 : ℂ) else 0
  have heq : ∀ t : ℝ, φ t = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), c m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ)) := fun t ↦ by
    rw [Finset.sum_insert (by norm_num : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    have hneg1 : c (-1) = 1 / 2 := by simp [c]
    have h0 : c 0 = 1 := by simp [c]
    have h1 : c 1 = 1 / 2 := by simp [c]
    rw [hneg1, h0, h1]; dsimp [φ, τ]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    rw [Complex.ofReal_add, Complex.ofReal_one, real_cos_four_eq_exp_sum]; ring
  have hcoeff := fourierSeriesCoeff_eq_of_eq_sum hτ {-1, 0, 1} c hcont hper
    (fun m hm ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                   simp [c, hm.1, hm.2.1, hm.2.2]) heq
  have hband : HasBandlimitedFourierSeries hτ φ 1 := by
    rw [hasBandlimitedFourierSeries_iff]
    refine ⟨hcont, hper, fun m hm ↦ ?_⟩
    rw [hcoeff, lt_abs] at *
    have hne : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := by omega
    simp [c, hne.1, hne.2.1, hne.2.2]
  have hden : ∀ (k : Fin 2) (n : Fin 4), 1 - pronyNodes τ τs k * xi 4 n.val ≠ 0 :=
    pronyNode_four_ne_zero τs fun k ↦ match k with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
  have hsig : tofSampleVec 4 Γ τs φ T =
      circConv (fun n : Fin 4 ↦ φ ((n.val : ℝ) * T))
        (modulatedRationalSpikeModel 4 M Γ (pronyNodes τ τs)) :=
    signal_model_nyquist_modulated_eq M (by norm_num) (by norm_num)
      (by norm_num) hband (by dsimp [M]; omega) hden
  have hnz : tofSampleVec 4 Γ τs φ T ≠ 0 := by
    intro hz
    have h0 := congrArg Complex.re (congrFun hz 0)
    rw [tofSampleVec_apply, Fin.sum_univ_two] at h0
    dsimp [φ, Γ, τs, T] at h0
    simp only [Nat.cast_zero, zero_mul, zero_sub, one_mul] at h0
    have hcos0 : 1 + Real.cos (2 * Real.pi * -(1 / 2) / 4) = 1 + √2 / 2 := by
      rw [show 2 * Real.pi * -(1 / 2 : ℝ) / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
        Real.cos_pi_div_four]
    have hcos1 : 1 + Real.cos (2 * Real.pi * -(3 / 2) / 4) = 1 - √2 / 2 := by
      rw [show 2 * Real.pi * -(3 / 2 : ℝ) / 4 = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    have hre : (2 * ((1 + Real.cos (2 * Real.pi * -(3 / 2 : ℝ) / 4) : ℝ) : ℂ)).re =
        2 * (1 + Real.cos (2 * Real.pi * -(3 / 2 : ℝ) / 4)) := by norm_cast
    rw [Complex.ofReal_re, hre, hcos0, hcos1] at h0
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨T, τ, hτ, Γ, τs, φ, M, by norm_num, by norm_num, by norm_num, hband,
    by dsimp [M]; omega, hden, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun k m hm ↦ ?_,
    fun k ↦ ?_, fun t ↦ rfl, hsig, hnz⟩
  · fin_cases k <;> simp [τs, τ] <;> norm_num
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [τs] at hk ⊢ <;> norm_num at hk
  · fin_cases k
    · simp [τs, T] at hm
      have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h0 : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      omega
    · simp [τs, T] at hm
      have h2 : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
      have h1 : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < m)
      omega
  · fin_cases k <;> simp [Γ]

end Papers.arxiv_2411_00893
