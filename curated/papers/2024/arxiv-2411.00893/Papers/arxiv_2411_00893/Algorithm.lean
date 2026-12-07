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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2411_00893.Defs
public import Papers.arxiv_2411_00893.Optimization
public import Papers.arxiv_2411_00893.PronyRecovery
public import Papers.arxiv_2411_00893.SignalModel

/-!
# Blind ToF Imaging Algorithm, Random-Phase Initialization, and Recovery Guarantees

Formalization of Algorithm 1 (`alg:sparse recovery`, `SBD.tex:653-675`), random-phase kernel
initialization `\eqref{eq:ini}` (`SBD.tex:686-690`), stopping criterion
`\eqref{eq:stopping criterion}` (`SBD.tex:691-696`), physical depth-delay conversion
(`SBD.tex:226, 858`), and noiseless fixed-point recovery for `arXiv:2411.00893v1` (Ruiming Guo
and Ayush Bhandari, *Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with
Unknown Kernels*), using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Depth-delay relations (`SBD.tex:226, 858`)**: `depthFromDelay`, `delayFromDepth`,
   `depthFromDelay_delayFromDepth`, `delayFromDepth_depthFromDelay`, `depthSeparation`,
   `depthSeparation_eq_abs_sub`.
2. **Random-phase initialization & DFT Plancherel (`SBD.tex:686-690`)**: `initKernelComplex`,
   `initKernelEstimate_eq_re`, `dftVec_initKernelComplex`, `norm_dftVec_initKernelComplex`,
   `sum_norm_sq_dftVec`, `initKernelComplex_energy_eq`, `initKernelEstimate_energy_le`,
   `initKernelEstimate_zero_phase`, `conjFreqIndex`, `initKernelEstimate_hermitian_phase`.
3. **Stopping criterion & Algorithm 1 (`SBD.tex:653-675, 691-696`)**:
   `stoppingCriterion_iff_sq`, `stoppingCriterion_iff_mse`, `stoppingCriterion_mono`,
   `stoppingCriterion_zero_iff`, `polyOfVec`, `vecOfPoly`, `evalRatioVec`, `extractDelays`,
   `extractAmplitudes`, `reconstructSpikeSignal`, `p1KktUpdate`, `BlindToFState`,
   `initBlindToFState`, `runP1Inner`, `p2OuterStep`, `runBlindToFOp`, `runBlindToF`,
   `runP1Inner_terminated_spec`, `p2OuterStep_descent`, `runBlindToFOp_terminated_spec`,
   `runBlindToF_terminated_spec`, `runBlindToF_terminates_after_p2`.
4. **Circulant invertibility & noiseless recovery**: `isUnit_circulant_of_dftVec_ne_zero`,
   `extractParams_eq_true`, `demodulated_signal_model_eq`,
   `blindToF_oneSided_fixed_point_recovery`, `blindToF_bandlimited_fixed_point_recovery`.
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex

/-! ### 1. Depth-delay physical conversion and inter-object separation -/

/-- Target depth $d = c \tau / 2$ corresponding to round-trip time delay $\tau$ and speed of
light $c$ (`SBD.tex:226`). -/
noncomputable def depthFromDelay (c τk : ℝ) : ℝ := c * τk / 2

theorem depthFromDelay_def (c τk : ℝ) : depthFromDelay c τk = c * τk / 2 := by
  unfold depthFromDelay; rfl

/-- Round-trip time delay $\tau = 2 d / c$ corresponding to target depth $d$ (`SBD.tex:226`). -/
noncomputable def delayFromDepth (c dk : ℝ) : ℝ := 2 * dk / c

theorem delayFromDepth_def (c dk : ℝ) : delayFromDepth c dk = 2 * dk / c := by
  unfold delayFromDepth; rfl

/-- Round-trip inversion `depthFromDelay c (delayFromDepth c d) = d` for `c ≠ 0`. -/
theorem depthFromDelay_delayFromDepth {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    depthFromDelay c (delayFromDepth c d) = d := by
  rw [depthFromDelay_def, delayFromDepth_def]; field_simp [hc]

/-- Round-trip inversion `delayFromDepth c (depthFromDelay c τk) = τk` for `c ≠ 0`. -/
theorem delayFromDepth_depthFromDelay {c : ℝ} (hc : c ≠ 0) (τk : ℝ) :
    delayFromDepth c (depthFromDelay c τk) = τk := by
  rw [delayFromDepth_def, depthFromDelay_def]; field_simp [hc]

/-- Inter-object depth separation $\Delta d_{mk} = |\tau_m - \tau_k| c / 2$ (`SBD.tex:858`). -/
noncomputable def depthSeparation (c τ₁ τ₂ : ℝ) : ℝ := |τ₁ - τ₂| * c / 2

theorem depthSeparation_def (c τ₁ τ₂ : ℝ) :
    depthSeparation c τ₁ τ₂ = |τ₁ - τ₂| * c / 2 := by
  unfold depthSeparation; rfl

/-- Equivalence between `depthSeparation c τ₁ τ₂` and `|depthFromDelay c τ₁ -
depthFromDelay c τ₂|` for `0 ≤ c`. -/
theorem depthSeparation_eq_abs_sub {c : ℝ} (hc : 0 ≤ c) (τ₁ τ₂ : ℝ) :
    depthSeparation c τ₁ τ₂ = |depthFromDelay c τ₁ - depthFromDelay c τ₂| := by
  rw [depthSeparation_def, depthFromDelay_def, depthFromDelay_def]
  have h1 : c * τ₁ / 2 - c * τ₂ / 2 = (c / 2) * (τ₁ - τ₂) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]; ring

/-! ### 2. DFT Plancherel identity and random-phase kernel initialization (`\eqref{eq:ini}`) -/

private lemma xi_add' (N : ℕ) (a b : ℤ) : xi N (a + b) = xi N a * xi N b := by
  rw [xi_def, xi_def, xi_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma xi_eq_one_iff' {N : ℕ} (hN : 0 < N) (m : ℤ) : xi N m = 1 ↔ (N : ℤ) ∣ m := by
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
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; field_simp [hN']⟩

private lemma xi_eq_of_modEq' {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a ≡ b [ZMOD N]) :
    xi N a = xi N b := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  rw [show a = b + (N : ℤ) * (-q) by linarith, xi_add',
    (xi_eq_one_iff' hN _).mpr ⟨-q, rfl⟩, mul_one]

private lemma star_xi (N : ℕ) (m : ℤ) : star (xi N m) = xi N (-m) := by
  rw [xi_def, xi_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, Complex.conj_natCast]
  push_cast; ring

private lemma sum_star_mulVec_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) :
    ∑ k : m, star ((M *ᵥ x) k) * (M *ᵥ x) k =
      ∑ i : n, star (x i) * ((Mᴴ * M) *ᵥ x) i := by
  calc ∑ k : m, star ((M *ᵥ x) k) * (M *ᵥ x) k
      = ∑ k : m, (∑ i : n, star (x i) * star (M k i)) * (M *ᵥ x) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; rw [Matrix.mulVec, dotProduct, star_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, mul_comm]
    _ = ∑ i : n, star (x i) * ∑ k : m, star (M k i) * (M *ᵥ x) k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : n, star (x i) * ((Mᴴ * M) *ᵥ x) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
          simp [Matrix.conjTranspose_apply]

private lemma wMat_conjTranspose_mul_wMat {N : ℕ} (hN : 0 < N) :
    (wMat N N)ᴴ * wMat N N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hconj : (wMat N N)ᴴ = (N : ℂ) • vMat N N := by
    ext i j
    rw [Matrix.conjTranspose_apply, wMat_apply, star_xi, Matrix.smul_apply, smul_eq_mul,
      vMat_apply, mul_inv_cancel_left₀ hNC]
    congr 1; ring
  rw [hconj, Matrix.smul_mul, vMat_mul_wMat hN]

/-- DFT Parseval / Plancherel identity: `∑ k, ‖dftVec f k‖ ^ 2 = N * ∑ n, ‖f n‖ ^ 2`. -/
theorem sum_norm_sq_dftVec {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) :
    ∑ k : Fin N, ‖dftVec f k‖ ^ 2 = (N : ℝ) * ∑ n : Fin N, ‖f n‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have hsumC : ((∑ k : Fin N, ‖dftVec f k‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ∑ n : Fin N, ‖f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [← hnorm, dftVec_def]
    rw [sum_star_mulVec_self, wMat_conjTranspose_mul_wMat hN, Matrix.smul_mulVec,
      Matrix.one_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]; ring
  exact Complex.ofReal_injective hsumC

/-- Complex random-phase initialization vector prior to taking the real part in `\eqref{eq:ini}`:
$\mathbf{V}_N^N \mathrm{diag}(e^{i\mathbf{w}}) \mathbf{W}_N^N \mathbf{g}$. -/
noncomputable def initKernelComplex {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ) : Fin N → ℂ :=
  vMat N N *ᵥ ((Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (w k : ℂ))) *ᵥ (wMat N N *ᵥ g))

theorem initKernelComplex_def {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ) :
    initKernelComplex w g =
      vMat N N *ᵥ ((Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (w k : ℂ))) *ᵥ
        (wMat N N *ᵥ g)) := by
  unfold initKernelComplex; rfl

/-- `initKernelEstimate w g n` equals `(initKernelComplex w g n).re`. -/
theorem initKernelEstimate_eq_re {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ) (n : Fin N) :
    initKernelEstimate w g n = (initKernelComplex w g n).re := by
  rw [initKernelEstimate_def, initKernelComplex_def]

/-- Frequency-domain effect of random-phase initialization:
`dftVec (initKernelComplex w g) k = exp(i * w k) * dftVec g k`. -/
theorem dftVec_initKernelComplex {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (g : Fin N → ℂ)
    (k : Fin N) :
    dftVec (initKernelComplex w g) k = Complex.exp (Complex.I * (w k : ℂ)) * dftVec g k := by
  rw [initKernelComplex_def, dftVec_def, Matrix.mulVec_mulVec, wMat_mul_vMat hN,
    Matrix.one_mulVec, Matrix.mulVec_diagonal, dftVec_def]

/-- Spectral magnitude preservation: `‖dftVec (initKernelComplex w g) k‖ = ‖dftVec g k‖`
for every frequency bin `k`. -/
theorem norm_dftVec_initKernelComplex {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (g : Fin N → ℂ)
    (k : Fin N) :
    ‖dftVec (initKernelComplex w g) k‖ = ‖dftVec g k‖ := by
  rw [dftVec_initKernelComplex hN w g k, norm_mul,
    show Complex.I * (w k : ℂ) = ((w k : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact time-domain energy conservation for `initKernelComplex`:
`∑ n, ‖initKernelComplex w g n‖ ^ 2 = ∑ n, ‖g n‖ ^ 2`. -/
theorem initKernelComplex_energy_eq {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (g : Fin N → ℂ) :
    ∑ n : Fin N, ‖initKernelComplex w g n‖ ^ 2 = ∑ n : Fin N, ‖g n‖ ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine mul_left_cancel₀ hNr ?_
  rw [← sum_norm_sq_dftVec hN (initKernelComplex w g), ← sum_norm_sq_dftVec hN g]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_dftVec_initKernelComplex hN w g k]

/-- Energy non-expansion for the real random-phase initialization `initKernelEstimate`:
`∑ n, initKernelEstimate w g n ^ 2 ≤ ∑ n, ‖g n‖ ^ 2`. -/
theorem initKernelEstimate_energy_le {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (g : Fin N → ℂ) :
    ∑ n : Fin N, initKernelEstimate w g n ^ 2 ≤ ∑ n : Fin N, ‖g n‖ ^ 2 := by
  calc ∑ n : Fin N, initKernelEstimate w g n ^ 2
      = ∑ n : Fin N, (initKernelComplex w g n).re ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [initKernelEstimate_eq_re]
    _ ≤ ∑ n : Fin N, ‖initKernelComplex w g n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have habs : |(initKernelComplex w g n).re| ≤ ‖initKernelComplex w g n‖ :=
            Complex.abs_re_le_norm _
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr habs
    _ = ∑ n : Fin N, ‖g n‖ ^ 2 := initKernelComplex_energy_eq hN w g

/-- At zero phase vector `w = 0`, `initKernelEstimate 0 g` reproduces every real measurement vector
`g` identically. -/
theorem initKernelEstimate_zero_phase {N : ℕ} (hN : 0 < N) (g : Fin N → ℂ)
    (hreal : ∀ n : Fin N, (g n).im = 0) :
    (fun n : Fin N ↦ (initKernelEstimate 0 g n : ℂ)) = g := by
  have hcomp : initKernelComplex 0 g = g := by
    rw [initKernelComplex_def]
    have hdiag :
        (Matrix.diagonal fun k : Fin N ↦ Complex.exp (Complex.I * (((0 : Fin N → ℝ) k : ℝ) : ℂ))) =
          1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.one_mulVec, Matrix.mulVec_mulVec, vMat_mul_wMat hN, Matrix.one_mulVec]
  ext n; rw [initKernelEstimate_eq_re, hcomp]
  exact Complex.ext rfl (hreal n).symm

/-- Conjugate-symmetric frequency index `k ↦ (N - k) % N` on `Fin N`. -/
def conjFreqIndex {N : ℕ} (hN : 0 < N) (k : Fin N) : Fin N :=
  ⟨(N - k.val) % N, Nat.mod_lt _ hN⟩

theorem conjFreqIndex_def {N : ℕ} (hN : 0 < N) (k : Fin N) :
    conjFreqIndex hN k = ⟨(N - k.val) % N, Nat.mod_lt _ hN⟩ := by
  unfold conjFreqIndex; rfl

private lemma conjFreqIndex_involutive {N : ℕ} (hN : 0 < N) :
    Function.Involutive (conjFreqIndex hN) := fun k ↦ by
  ext; dsimp only [conjFreqIndex]
  by_cases hk : k.val = 0
  · simp [hk]
  · have hklt := k.isLt
    rw [Nat.mod_eq_of_lt (Nat.sub_lt hN (Nat.pos_of_ne_zero hk))]
    rw [show N - (N - k.val) = k.val by omega, Nat.mod_eq_of_lt hklt]

private lemma xi_mul_conjFreqIndex {N : ℕ} (hN : 0 < N) (n k : Fin N) :
    star (xi N ((n.val : ℤ) * (k.val : ℤ))) =
      xi N ((n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ)) := by
  rw [star_xi]
  refine xi_eq_of_modEq' hN (Int.modEq_iff_dvd.mpr ?_)
  have hdvd : (N : ℤ) ∣ (k.val : ℤ) + ((conjFreqIndex hN k).val : ℤ) := by
    dsimp only [conjFreqIndex]
    by_cases hk : k.val = 0
    · simp [hk]
    · have hklt := k.isLt
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hN (Nat.pos_of_ne_zero hk))]
      rw [show (k.val : ℤ) + ((N - k.val : ℕ) : ℤ) = (N : ℤ) by omega]
  rw [show (n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ) - -((n.val : ℤ) * (k.val : ℤ)) =
      (n.val : ℤ) * ((k.val : ℤ) + ((conjFreqIndex hN k).val : ℤ)) by ring]
  exact dvd_mul_of_dvd_right hdvd _

/-- Hermitian phase symmetry preserves real-valuedness and exact Euclidean energy under
random-phase kernel initialization `\eqref{eq:ini}`. -/
theorem initKernelEstimate_hermitian_phase {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ)
    (g : Fin N → ℂ) (hreal : ∀ n : Fin N, (g n).im = 0)
    (hw : ∀ k : Fin N,
      Complex.exp (Complex.I * (w (conjFreqIndex hN k) : ℂ)) =
        star (Complex.exp (Complex.I * (w k : ℂ)))) :
    (fun n : Fin N ↦ (initKernelEstimate w g n : ℂ)) = initKernelComplex w g ∧
      ∑ n : Fin N, initKernelEstimate w g n ^ 2 = ∑ n : Fin N, ‖g n‖ ^ 2 := by
  have hdft_conj : ∀ k : Fin N, star (dftVec g k) = dftVec g (conjFreqIndex hN k) := fun k ↦ by
    rw [dftVec_apply, dftVec_apply, star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hgn : star (g n) = g n := Complex.conj_eq_iff_im.mpr (hreal n)
    have hxi : star (xi N (-((n.val : ℤ) * (k.val : ℤ)))) =
        xi N (-((n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ))) := by
      calc star (xi N (-((n.val : ℤ) * (k.val : ℤ))))
          = xi N ((n.val : ℤ) * (k.val : ℤ)) := by rw [star_xi, neg_neg]
        _ = star (star (xi N ((n.val : ℤ) * (k.val : ℤ)))) := (star_star _).symm
        _ = star (xi N ((n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ))) := by
            rw [xi_mul_conjFreqIndex hN n k]
        _ = xi N (-((n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ))) := star_xi _ _
    rw [star_mul, hgn, hxi, mul_comm]
  have him : ∀ n : Fin N, (initKernelComplex w g n).im = 0 := fun n ↦ by
    rw [← Complex.conj_eq_iff_im]
    change star (initKernelComplex w g n) = initKernelComplex w g n
    have hformula : ∀ n' : Fin N, initKernelComplex w g n' =
        (N : ℂ)⁻¹ * ∑ k : Fin N, xi N ((n'.val : ℤ) * (k.val : ℤ)) *
          (Complex.exp (Complex.I * (w k : ℂ)) * dftVec g k) := fun n' ↦ by
      rw [initKernelComplex_def, ← dftVec_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [vMat_apply, Matrix.mulVec_diagonal]; ring
    have hsum_eq :
        ∑ k : Fin N, star (xi N ((n.val : ℤ) * (k.val : ℤ)) *
          (Complex.exp (Complex.I * (w k : ℂ)) * dftVec g k)) =
        ∑ k : Fin N, xi N ((n.val : ℤ) * (k.val : ℤ)) *
          (Complex.exp (Complex.I * (w k : ℂ)) * dftVec g k) := by
      let e : Fin N ≃ Fin N := Equiv.ofBijective (conjFreqIndex hN)
        (conjFreqIndex_involutive hN).bijective
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      change star (xi N ((n.val : ℤ) * (k.val : ℤ)) *
          (Complex.exp (Complex.I * (w k : ℂ)) * dftVec g k)) =
        xi N ((n.val : ℤ) * ((conjFreqIndex hN k).val : ℤ)) *
          (Complex.exp (Complex.I * (w (conjFreqIndex hN k) : ℂ)) *
            dftVec g (conjFreqIndex hN k))
      rw [star_mul, star_mul, xi_mul_conjFreqIndex hN n k, ← hw k, ← hdft_conj k]; ring
    rw [hformula n, star_mul, mul_comm, Complex.star_def, map_inv₀, Complex.conj_natCast,
      ← Complex.star_def, star_sum, hsum_eq]
  have hcoe : (fun n : Fin N ↦ (initKernelEstimate w g n : ℂ)) = initKernelComplex w g := by
    ext n; rw [initKernelEstimate_eq_re]; exact Complex.ext rfl (by simp [him n])
  refine ⟨hcoe, ?_⟩
  rw [← initKernelComplex_energy_eq hN w g]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [initKernelEstimate_eq_re]
  have hnorm : ‖initKernelComplex w g n‖ = |(initKernelComplex w g n).re| := by
    have hz : initKernelComplex w g n = ((initKernelComplex w g n).re : ℂ) :=
      Complex.ext rfl (by simp [him n])
    conv_lhs => rw [hz, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, sq_abs]

/-! ### 3. Stopping criterion and Algorithm 1 (`alg:sparse recovery`) -/

/-- Equivalence between `stoppingCriterion g φ d σ` and `0 ≤ σ ∧ globalObjective g φ d ≤ σ ^ 2`.
-/
theorem stoppingCriterion_iff_sq {N : ℕ} (g φ d : Fin N → ℂ) (σ : ℝ) :
    stoppingCriterion g φ d σ ↔ 0 ≤ σ ∧ globalObjective g φ d ≤ σ ^ 2 := by
  rw [stoppingCriterion_iff, Real.sqrt_le_iff]

/-- Equivalence between `stoppingCriterion g φ d σ` and the MSE bound
`(N : ℝ) * mse g (circConv φ d) ≤ σ ^ 2` for `0 ≤ σ`. -/
theorem stoppingCriterion_iff_mse {N : ℕ} (g φ d : Fin N → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    stoppingCriterion g φ d σ ↔ (N : ℝ) * mse g (circConv φ d) ≤ σ ^ 2 := by
  rw [stoppingCriterion_iff_sq, globalObjective_eq_mul_mse]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hσ, h⟩⟩

/-- Monotonicity of `stoppingCriterion` in the tolerance `σ`. -/
theorem stoppingCriterion_mono {N : ℕ} {g φ d : Fin N → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (h : stoppingCriterion g φ d σ₁) : stoppingCriterion g φ d σ₂ :=
  (stoppingCriterion_iff g φ d σ₂).mpr (((stoppingCriterion_iff g φ d σ₁).mp h).trans hσ)

/-- Exact zero-tolerance stopping condition: `stoppingCriterion g φ d 0 ↔ circConv φ d = g`. -/
theorem stoppingCriterion_zero_iff {N : ℕ} (g φ d : Fin N → ℂ) :
    stoppingCriterion g φ d 0 ↔ circConv φ d = g := by
  rw [stoppingCriterion_iff_sq, ← globalObjective_eq_zero_iff g φ d]
  constructor
  · rintro ⟨_, hle⟩
    exact le_antisymm (by simpa using hle) (globalObjective_nonneg g φ d)
  · intro h; simp [h]

/-- Construct the degree-`< d` polynomial $\sum_{k=0}^{d-1} c_k X^k$ from a coefficient vector
`c : Fin d → ℂ`. -/
noncomputable def polyOfVec {d : ℕ} (c : Fin d → ℂ) : ℂ[X] :=
  ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val

theorem polyOfVec_def {d : ℕ} (c : Fin d → ℂ) :
    polyOfVec c = ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val := by
  unfold polyOfVec; rfl

/-- Extract the first `d` coefficients `[P.coeff 0, ..., P.coeff (d - 1)]` of `P : ℂ[X]`. -/
noncomputable def vecOfPoly (d : ℕ) (P : ℂ[X]) : Fin d → ℂ :=
  fun k ↦ P.coeff k.val

theorem vecOfPoly_def (d : ℕ) (P : ℂ[X]) : vecOfPoly d P = fun k ↦ P.coeff k.val := by
  unfold vecOfPoly; rfl

@[simp]
theorem vecOfPoly_apply (d : ℕ) (P : ℂ[X]) (k : Fin d) : vecOfPoly d P k = P.coeff k.val := by
  unfold vecOfPoly; rfl

/-- Evaluating `polyOfVec c` agrees identically with `evalPolyVec c`. -/
theorem eval_polyOfVec {d : ℕ} (c : Fin d → ℂ) (z : ℂ) :
    (polyOfVec c).eval z = evalPolyVec c z := by
  rw [polyOfVec_def, evalPolyVec_def]
  change Polynomial.evalRingHom z _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Exact round-trip `polyOfVec (vecOfPoly d P) = P` when `P.natDegree < d`. -/
theorem polyOfVec_vecOfPoly {d : ℕ} {P : ℂ[X]} (hdeg : P.natDegree < d) :
    polyOfVec (vecOfPoly d P) = P := by
  rw [polyOfVec_def]
  simp_rw [vecOfPoly_apply, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Fin.sum_univ_eq_sum_range fun k ↦ Polynomial.monomial k (P.coeff k)]
  exact (Polynomial.as_sum_range' P d hdeg).symm

/-- Scalar homogeneity `polyOfVec (α • c) = α • polyOfVec c`. -/
theorem polyOfVec_smul {d : ℕ} (α : ℂ) (c : Fin d → ℂ) :
    polyOfVec (α • c) = α • polyOfVec c := by
  rw [polyOfVec_def, polyOfVec_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]; ring

/-- Evaluate the rational polynomial ratio $P(\xi_N^n) / Q(\xi_N^n)$ across all DFT nodes. -/
noncomputable def evalRatioVec {N K : ℕ} (p : Fin K → ℂ) (q : Fin (K + 1) → ℂ) : Fin N → ℂ :=
  fun n ↦ evalPolyVec p (xi N n.val) / evalPolyVec q (xi N n.val)

theorem evalRatioVec_def {N K : ℕ} (p : Fin K → ℂ) (q : Fin (K + 1) → ℂ) :
    evalRatioVec p q = fun n : Fin N ↦ evalPolyVec p (xi N n.val) / evalPolyVec q (xi N n.val) := by
  unfold evalRatioVec; rfl

/-- Delay extraction `\eqref{eq:parameter estimates}` via `delayFromNode` from nodes `u`. -/
noncomputable def extractDelays (τ : ℝ) {K : ℕ} (u : Fin K → ℂ) : Fin K → ℝ :=
  fun k ↦ delayFromNode τ (u k)

theorem extractDelays_def (τ : ℝ) {K : ℕ} (u : Fin K → ℂ) :
    extractDelays τ u = fun k ↦ delayFromNode τ (u k) := by
  unfold extractDelays; rfl

/-- Amplitude extraction `\eqref{eq:parameter estimates}` via `residueAmplitude` from `(p, q)`
and nodes `u`. -/
noncomputable def extractAmplitudes (N : ℕ) {K : ℕ} (p : Fin K → ℂ) (q : Fin (K + 1) → ℂ)
    (u : Fin K → ℂ) : Fin K → ℂ :=
  fun k ↦ residueAmplitude N (polyOfVec p) (polyOfVec q) (u k)

theorem extractAmplitudes_def (N : ℕ) {K : ℕ} (p : Fin K → ℂ) (q : Fin (K + 1) → ℂ)
    (u : Fin K → ℂ) :
    extractAmplitudes N p q u =
      fun k ↦ residueAmplitude N (polyOfVec p) (polyOfVec q) (u k) := by
  unfold extractAmplitudes; rfl

/-- Sparse spike-signal reconstruction (`SBD.tex:581`) via `\eqref{eq:parameter estimates}` and
`\eqref{eq:circ model}`. -/
noncomputable def reconstructSpikeSignal (N : ℕ) {K : ℕ} (τ : ℝ) (p : Fin K → ℂ)
    (q : Fin (K + 1) → ℂ) (u : Fin K → ℂ) : Fin N → ℂ :=
  rationalSpikeModel N (extractAmplitudes N p q u) (pronyNodes τ (extractDelays τ u))

theorem reconstructSpikeSignal_def (N : ℕ) {K : ℕ} (τ : ℝ) (p : Fin K → ℂ)
    (q : Fin (K + 1) → ℂ) (u : Fin K → ℂ) :
    reconstructSpikeSignal N τ p q u =
      rationalSpikeModel N (extractAmplitudes N p q u) (pronyNodes τ (extractDelays τ u)) := by
  unfold reconstructSpikeSignal; rfl

/-- Single inner KKT update `\eqref{eq:optimal solution}` of sub-problem P1. -/
noncomputable def p1KktUpdate {N K : ℕ} (φ g : Fin N → ℂ) (q0 qj : Fin (K + 1) → ℂ) :
    (Fin (K + 1) → ℂ) × (Fin K → ℂ) :=
  let d0 := p1InitialEstimate φ g
  let u := p1Residual φ g d0
  let C := p1MatC φ d0 qj
  let sol := (kktMatrix C (Sum.elim q0 (0 : Fin K → ℂ)))⁻¹ *ᵥ kktRhs C u
  (sol ∘ Sum.inl ∘ Sum.inl, sol ∘ Sum.inl ∘ Sum.inr)

theorem p1KktUpdate_def {N K : ℕ} (φ g : Fin N → ℂ) (q0 qj : Fin (K + 1) → ℂ) :
    p1KktUpdate φ g q0 qj =
      let d0 := p1InitialEstimate φ g
      let u := p1Residual φ g d0
      let C := p1MatC φ d0 qj
      let sol := (kktMatrix C (Sum.elim q0 (0 : Fin K → ℂ)))⁻¹ *ᵥ kktRhs C u
      (sol ∘ Sum.inl ∘ Sum.inl, sol ∘ Sum.inl ∘ Sum.inr) := by
  unfold p1KktUpdate; rfl

/-- State record for Algorithm 1 (`alg:sparse recovery`, `SBD.tex:653-675`). -/
structure BlindToFState (N K : ℕ) where
  /-- Current kernel estimate $\boldsymbol{\varphi}$. -/
  phi : Fin N → ℂ
  /-- Current rational spike-sequence estimate $\mathbf{d}$. -/
  d : Fin N → ℂ
  /-- Current denominator polynomial coefficients $\mathbf{q}$. -/
  q : Fin (K + 1) → ℂ
  /-- Current numerator polynomial coefficients $\mathbf{p}$. -/
  p : Fin K → ℂ
  /-- Whether `\eqref{eq:stopping criterion}` has triggered early termination. -/
  terminated : Bool

/-- Initial state for Algorithm 1 using the random-phase kernel initialization `\eqref{eq:ini}`
and initial P1 deconvolution estimate `p1InitialEstimate`. -/
noncomputable def initBlindToFState {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) : BlindToFState N K :=
  let phi0 : Fin N → ℂ := fun n ↦ (initKernelEstimate w g n : ℂ)
  { phi := phi0
    d := p1InitialEstimate phi0 g
    q := q0
    p := p0
    terminated := false }

theorem initBlindToFState_def {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) :
    initBlindToFState w g q0 p0 =
      let phi0 : Fin N → ℂ := fun n ↦ (initKernelEstimate w g n : ℂ)
      { phi := phi0
        d := p1InitialEstimate phi0 g
        q := q0
        p := p0
        terminated := false } := by
  unfold initBlindToFState; rfl

/-- Inner P1 KKT iteration loop (`j = 1, ..., jmax` in Algorithm 1), updating `(q, p)` via
`p1KktUpdate`, setting `d = evalRatioVec p q`, and checking `stoppingCriterion`. -/
noncomputable def runP1Inner {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ) :
    ℕ → BlindToFState N K → BlindToFState N K
  | 0 => fun st ↦ st
  | j + 1 => fun st ↦
    if st.terminated then st
    else
      let qp := p1KktUpdate st.phi g q0 st.q
      let d' := evalRatioVec qp.2 qp.1
      let term := @ite Bool (stoppingCriterion g st.phi d' σ) (Classical.propDecidable _) true false
      runP1Inner g q0 σ j { st with d := d', q := qp.1, p := qp.2, terminated := term }

theorem runP1Inner_zero {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (st : BlindToFState N K) : runP1Inner g q0 σ 0 st = st := by
  unfold runP1Inner; rfl

theorem runP1Inner_succ {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (j : ℕ) (st : BlindToFState N K) :
    runP1Inner g q0 σ (j + 1) st =
      if st.terminated then st
      else
        let qp := p1KktUpdate st.phi g q0 st.q
        let d' := evalRatioVec qp.2 qp.1
        let term :=
          @ite Bool (stoppingCriterion g st.phi d' σ) (Classical.propDecidable _) true false
        runP1Inner g q0 σ j { st with d := d', q := qp.1, p := qp.2, terminated := term } := by
  conv_lhs => unfold runP1Inner

/-- Outer P2 kernel update (`\eqref{eq:opt phi}`) with stopping criterion check (lines 11-14 of
Algorithm 1). -/
noncomputable def p2OuterStep {N K : ℕ} (g : Fin N → ℂ) (σ : ℝ) (st : BlindToFState N K) :
    BlindToFState N K :=
  if st.terminated then st
  else
    let phi' := p2LeastSquaresUpdate st.d g
    let term := @ite Bool (stoppingCriterion g phi' st.d σ) (Classical.propDecidable _) true false
    { st with phi := phi', terminated := term }

theorem p2OuterStep_def {N K : ℕ} (g : Fin N → ℂ) (σ : ℝ) (st : BlindToFState N K) :
    p2OuterStep g σ st =
      if st.terminated then st
      else
        let phi' := p2LeastSquaresUpdate st.d g
        let term :=
          @ite Bool (stoppingCriterion g phi' st.d σ) (Classical.propDecidable _) true false
        { st with phi := phi', terminated := term } := by
  unfold p2OuterStep; rfl

/-- Outer alternating-minimization loop (lines 2-15 of Algorithm 1). -/
noncomputable def runBlindToFOp {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (jmax : ℕ) : ℕ → BlindToFState N K → BlindToFState N K
  | 0 => fun st ↦ st
  | l + 1 => fun st ↦
    if st.terminated then st
    else
      let st1 := runP1Inner g q0 σ jmax st
      let st2 := p2OuterStep g σ st1
      runBlindToFOp g q0 σ jmax l st2

theorem runBlindToFOp_zero {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (jmax : ℕ) (st : BlindToFState N K) : runBlindToFOp g q0 σ jmax 0 st = st := by
  unfold runBlindToFOp; rfl

theorem runBlindToFOp_succ {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (jmax l : ℕ) (st : BlindToFState N K) :
    runBlindToFOp g q0 σ jmax (l + 1) st =
      if st.terminated then st
      else
        let st1 := runP1Inner g q0 σ jmax st
        let st2 := p2OuterStep g σ st1
        runBlindToFOp g q0 σ jmax l st2 := by
  conv_lhs => unfold runBlindToFOp

/-- Complete Algorithm 1 (`alg:sparse recovery`, `SBD.tex:653-675`) combining random-phase
initialization `\eqref{eq:ini}` with `lmax` outer P1/P2 alternating iterations. -/
noncomputable def runBlindToF {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) (σ : ℝ) (jmax lmax : ℕ) :
    BlindToFState N K :=
  runBlindToFOp g q0 σ jmax lmax (initBlindToFState w g q0 p0)

theorem runBlindToF_def {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) (σ : ℝ) (jmax lmax : ℕ) :
    runBlindToF w g q0 p0 σ jmax lmax =
      runBlindToFOp g q0 σ jmax lmax (initBlindToFState w g q0 p0) := by
  unfold runBlindToF; rfl

/-- Termination soundness of `runP1Inner`: whenever `st.terminated = true` implies
`stoppingCriterion`, early termination of `runP1Inner` guarantees `stoppingCriterion`. -/
theorem runP1Inner_terminated_spec {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ) :
    ∀ (jmax : ℕ) (st : BlindToFState N K),
      (st.terminated = true → stoppingCriterion g st.phi st.d σ) →
      (runP1Inner g q0 σ jmax st).terminated = true →
      stoppingCriterion g (runP1Inner g q0 σ jmax st).phi
        (runP1Inner g q0 σ jmax st).d σ := by
  intro jmax
  induction jmax with
  | zero => intro st hst ht; rw [runP1Inner_zero] at ht ⊢; exact hst ht
  | succ j ih =>
    intro st hst ht
    rw [runP1Inner_succ] at ht ⊢
    by_cases h0 : st.terminated = true
    · simp only [h0, ↓reduceIte] at ht ⊢; exact hst h0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      refine ih _ (fun hterm ↦ ?_) ht
      dsimp only at hterm
      split_ifs at hterm with hstop
      exact hstop

/-- Descent and optimality of `p2OuterStep`: when `st.terminated = false` and
`IsUnit (gramMatrix (Matrix.circulant st.d))`, `p2OuterStep` weakly decreases `globalObjective`
to `0`, solves `circConv st'.phi st'.d = g`, and triggers `stoppingCriterion` for every `σ ≥ 0`. -/
theorem p2OuterStep_descent {N K : ℕ} (g : Fin N → ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (st : BlindToFState N K) (hnt : st.terminated = false)
    (hGd : IsUnit (gramMatrix (Matrix.circulant st.d))) :
    let st' := p2OuterStep g σ st
    st'.d = st.d ∧
      globalObjective g st'.phi st'.d ≤ globalObjective g st.phi st.d ∧
      globalObjective g st'.phi st'.d = 0 ∧
      circConv st'.phi st'.d = g ∧
      (st'.terminated = true ∧ stoppingCriterion g st'.phi st'.d σ) := by
  dsimp only
  obtain ⟨_, hcirc, hobj0, hmin, _⟩ := p2LeastSquaresUpdate_isLeastSquares st.d g hGd
  have hstop : stoppingCriterion g (p2LeastSquaresUpdate st.d g) st.d σ := by
    rw [stoppingCriterion_iff_sq, hobj0]; exact ⟨hσ, sq_nonneg σ⟩
  have hstep : p2OuterStep g σ st =
      { st with phi := p2LeastSquaresUpdate st.d g, terminated := true } := by
    rw [p2OuterStep_def, hnt]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, hstop]
  rw [hstep]
  exact ⟨rfl, hmin st.phi, hobj0, hcirc, rfl, hstop⟩

/-- Termination soundness of `runBlindToFOp`. -/
theorem runBlindToFOp_terminated_spec {N K : ℕ} (g : Fin N → ℂ) (q0 : Fin (K + 1) → ℂ) (σ : ℝ)
    (jmax : ℕ) :
    ∀ (lmax : ℕ) (st : BlindToFState N K),
      (st.terminated = true → stoppingCriterion g st.phi st.d σ) →
      (runBlindToFOp g q0 σ jmax lmax st).terminated = true →
      stoppingCriterion g (runBlindToFOp g q0 σ jmax lmax st).phi
        (runBlindToFOp g q0 σ jmax lmax st).d σ := by
  intro lmax
  induction lmax with
  | zero => intro st hst ht; rw [runBlindToFOp_zero] at ht ⊢; exact hst ht
  | succ l ih =>
    intro st hst ht
    rw [runBlindToFOp_succ] at ht ⊢
    by_cases h0 : st.terminated = true
    · simp only [h0, ↓reduceIte] at ht ⊢; exact hst h0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      refine ih _ (fun hterm ↦ ?_) ht
      rw [p2OuterStep_def] at hterm ⊢
      by_cases h1 : (runP1Inner g q0 σ jmax st).terminated = true
      · simp only [h1, ↓reduceIte]
        exact runP1Inner_terminated_spec g q0 σ jmax st hst h1
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
        split_ifs at hterm with hstop
        exact hstop

/-- Any terminating run of `runBlindToF` satisfies `stoppingCriterion` (hence MSE and `ℓ²` bounds).
-/
theorem runBlindToF_terminated_spec {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) (σ : ℝ) (jmax lmax : ℕ)
    (ht : (runBlindToF w g q0 p0 σ jmax lmax).terminated = true) :
    stoppingCriterion g (runBlindToF w g q0 p0 σ jmax lmax).phi
      (runBlindToF w g q0 p0 σ jmax lmax).d σ := by
  rw [runBlindToF_def] at ht ⊢
  refine runBlindToFOp_terminated_spec g q0 σ jmax lmax _ (fun hinit ↦ ?_) ht
  simp [initBlindToFState_def] at hinit

/-- If the first outer cycle either terminates inside P1 or reaches a P2 iterate whose spike
circulant matrix has invertible Gram matrix, then `runBlindToF` terminates within `lmax ≥ 1`
cycles and returns a solution satisfying `stoppingCriterion`. -/
theorem runBlindToF_terminates_after_p2 {N K : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ)
    (q0 : Fin (K + 1) → ℂ) (p0 : Fin K → ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (jmax lmax : ℕ) (hl : 1 ≤ lmax)
    (hGd : let st1 := runP1Inner g q0 σ jmax (initBlindToFState w g q0 p0)
           st1.terminated = true ∨ IsUnit (gramMatrix (Matrix.circulant st1.d))) :
    let res := runBlindToF w g q0 p0 σ jmax lmax
    res.terminated = true ∧ stoppingCriterion g res.phi res.d σ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  dsimp only
  set st0 := initBlindToFState w g q0 p0
  set st1 := runP1Inner g q0 σ jmax st0
  have hst0_nt : (initBlindToFState w g q0 p0).terminated = false := rfl
  have hst2_term : (p2OuterStep g σ st1).terminated = true := by
    rcases hGd with ht | hunit
    · rw [p2OuterStep_def, ht]; exact ht
    · by_cases ht : st1.terminated = true
      · rw [p2OuterStep_def, ht]; exact ht
      · exact (p2OuterStep_descent g hσ st1 (Bool.eq_false_iff.mpr ht) hunit).2.2.2.2.1
  have hconst : ∀ m : ℕ, (runBlindToFOp g q0 σ jmax m (p2OuterStep g σ st1)).terminated = true := by
    intro m
    cases m with
    | zero => rw [runBlindToFOp_zero]; exact hst2_term
    | succ m => rw [runBlindToFOp_succ, hst2_term]; exact hst2_term
  have hres_term : (runBlindToF w g q0 p0 σ jmax (l + 1)).terminated = true := by
    rw [runBlindToF_def, runBlindToFOp_succ, hst0_nt]
    exact hconst l
  exact ⟨hres_term, runBlindToF_terminated_spec w g q0 p0 σ jmax (l + 1) hres_term⟩

/-! ### 4. Circulant invertibility, parameter extraction, and noiseless recovery -/

/-- DFT criterion for circulant invertibility: for `0 < N`, if every DFT mode `dftVec f l` is
nonzero, then both `Matrix.circulant f` and `gramMatrix (Matrix.circulant f)` are invertible. -/
theorem isUnit_circulant_of_dftVec_ne_zero {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ)
    (hdft : ∀ l : Fin N, dftVec f l ≠ 0) :
    IsUnit (Matrix.circulant f) ∧ IsUnit (gramMatrix (Matrix.circulant f)) := by
  have hdiag := circulant_dft_diag hN f
  have hdet_diag : (Matrix.diagonal (dftVec f)).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun l _ ↦ hdft l
  have hdet_prod : (wMat N N).det * (Matrix.circulant f).det * (vMat N N).det ≠ 0 := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hdiag]; exact hdet_diag
  have hdetT : IsUnit (Matrix.circulant f).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hdet_prod))
  have hT : IsUnit (Matrix.circulant f) := (Matrix.isUnit_iff_isUnit_det _).mpr hdetT
  have hdetH : IsUnit (Matrix.circulant f)ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hdetT.map (starRingEnd ℂ)
  have hG : IsUnit (gramMatrix (Matrix.circulant f)) := by
    rw [gramMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul]; exact hdetH.mul hdetT
  exact ⟨hT, hG⟩

/-- Scale-invariant exact parameter extraction from any nonzero scalar multiple `(α • p, α • q)`
of the canonical Prony polynomials `(pPolyOfNodes N Γ u, qPolyOfNodes u)`:
recovers the exact roots `(u k)⁻¹`, continuous-time delays `τs`, reflectivities `Γ`, and
`rationalSpikeModel N Γ u`. -/
theorem extractParams_eq_true {K N : ℕ} (hK : 0 < K) (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    {τs : Fin K → ℝ} (hIco : ∀ k : Fin K, τs k ∈ Set.Ico 0 τ) (hinj : Function.Injective τs)
    (Γ : Fin K → ℂ) (hgrid : ∀ k : Fin K, (pronyNodes τ τs k) ^ N ≠ 1)
    {α : ℂ} (hα : α ≠ 0) :
    let u := pronyNodes τ τs
    let q := α • vecOfPoly (K + 1) (qPolyOfNodes u)
    let p := α • vecOfPoly K (pPolyOfNodes N Γ u)
    polyOfVec q = α • qPolyOfNodes u ∧
      polyOfVec p = α • pPolyOfNodes N Γ u ∧
      (∀ z : ℂ, (polyOfVec q).IsRoot z ↔ ∃ k : Fin K, z = (u k)⁻¹) ∧
      extractDelays τ u = τs ∧
      extractAmplitudes N p q u = Γ ∧
      reconstructSpikeSignal N τ p q u = rationalSpikeModel N Γ u := by
  dsimp only
  set u := pronyNodes τ τs
  set q := α • vecOfPoly (K + 1) (qPolyOfNodes u)
  set p := α • vecOfPoly K (pPolyOfNodes N Γ u)
  have hdegQ : (qPolyOfNodes u).natDegree < K + 1 :=
    Nat.lt_succ_of_le (natDegree_qPolyOfNodes_le u)
  have hdegP : (pPolyOfNodes N Γ u).natDegree < K := by
    have hp := natDegree_pPolyOfNodes_le (K := K) N Γ u; omega
  have hpolyQ : polyOfVec q = α • qPolyOfNodes u := by
    dsimp [q]; rw [polyOfVec_smul, polyOfVec_vecOfPoly hdegQ]
  have hpolyP : polyOfVec p = α • pPolyOfNodes N Γ u := by
    dsimp [p]; rw [polyOfVec_smul, polyOfVec_vecOfPoly hdegP]
  have ⟨hu_inj, hu_ne⟩ := pronyNodes_injective_of_Ico hτ hIco hinj
  have hroots : ∀ z : ℂ, (polyOfVec q).IsRoot z ↔ ∃ k : Fin K, z = (u k)⁻¹ := fun z ↦ by
    rw [hpolyQ, Polynomial.IsRoot, Polynomial.eval_smul, smul_eq_mul, mul_eq_zero,
      or_iff_right hα]
    exact isRoot_qPolyOfNodes_iff hu_ne z
  have hτ_rec : extractDelays τ u = τs := funext fun k ↦ by
    rw [extractDelays_def]; dsimp only [u]; rw [pronyNodes_apply]
    exact delayFromNode_pronyNodes hτ (hIco k)
  have hΓ_rec : extractAmplitudes N p q u = Γ := funext fun k ↦ by
    rw [extractAmplitudes_def, hpolyP, hpolyQ]; dsimp only [u]
    rw [residueAmplitude_smul hα]
    exact residueAmplitude_eq N hN.ne' Γ (pronyNodes τ τs) hu_inj hu_ne k (hgrid k)
  have hd_rec : reconstructSpikeSignal N τ p q u = rationalSpikeModel N Γ u := by
    rw [reconstructSpikeSignal_def, hΓ_rec, hτ_rec]
  exact ⟨hpolyQ, hpolyP, hroots, hτ_rec, hΓ_rec, hd_rec⟩

/-- Demodulation of the bandlimited Nyquist sparse signal model: multiplying both `g` and `φVec`
by the DFT modulation character `xi N (M * n)` turns `modulatedRationalSpikeModel` into an exact
unmodulated convolution `circConv φ_mod (rationalSpikeModel N (fun k ↦ Γ k * u k ^ (-M)) u)`. -/
theorem demodulated_signal_model_eq {K N L : ℕ} {T τ : ℝ} {hτ : 0 < τ}
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ} (M : ℤ)
    (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    (hφ : HasBandlimitedFourierSeries hτ φ L)
    (hM : (L : ℤ) ≤ M ∧ (L : ℤ) ≤ (N : ℤ) - 1 - M)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0) :
    (fun n : Fin N ↦ xi N (M * (n.val : ℤ)) * tofSampleVec N Γ τs φ T n) =
      circConv (fun n : Fin N ↦ xi N (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T))
        (rationalSpikeModel N (fun k ↦ Γ k * pronyNodes τ τs k ^ (-M)) (pronyNodes τ τs)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hsig := signal_model_nyquist_modulated_eq (Γ := Γ) M hN hT hτN hφ hM hden
  ext n; rw [hsig, circConv_apply, circConv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hval : M * (n.val : ℤ) ≡ M * ((n - v).val : ℤ) + M * (v.val : ℤ) [ZMOD N] := by
    have hadd : (n.val : ℤ) ≡ ((n - v).val : ℤ) + (v.val : ℤ) [ZMOD N] := by
      conv_lhs => rw [← sub_add_cancel n v, Fin.val_add]
      push_cast; exact Int.mod_modEq _ _
    simpa only [mul_add] using hadd.mul_left M
  have hxi : xi N (M * (n.val : ℤ)) =
      xi N (M * ((n - v).val : ℤ)) * xi N (M * (v.val : ℤ)) := by
    rw [xi_eq_of_modEq' hN hval, xi_add']
  have hmod : xi N (M * (v.val : ℤ)) *
      modulatedRationalSpikeModel N M Γ (pronyNodes τ τs) v =
      rationalSpikeModel N (fun k ↦ Γ k * pronyNodes τ τs k ^ (-M)) (pronyNodes τ τs) v := by
    rw [modulatedRationalSpikeModel_def, rationalSpikeModel_def, ← mul_assoc, ← xi_add',
      show M * (v.val : ℤ) + -M * (v.val : ℤ) = 0 by ring, xi_zero, one_mul]
  rw [hxi, ← hmod]; ring

private lemma kkt_fixed_point_core {K N : ℕ} (hK : 0 < K) (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    {τs : Fin K → ℝ} (hIco : ∀ k : Fin K, τs k ∈ Set.Ico 0 τ) (hinj : Function.Injective τs)
    (Γ : Fin K → ℂ) (φVec g : Fin N → ℂ)
    (hgrid : ∀ k : Fin K, (pronyNodes τ τs k) ^ N ≠ 1)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0)
    (hsig : g = circConv φVec (rationalSpikeModel N Γ (pronyNodes τ τs)))
    (hGφ : IsUnit (gramMatrix (Matrix.circulant φVec)))
    (q0 : Fin (K + 1) → ℂ)
    (hq0 : parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes (pronyNodes τ τs))) ≠ 0)
    (hUkkt :
      let u := pronyNodes τ τs
      let d0 := p1InitialEstimate φVec g
      let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
      let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
      IsUnit (kktMatrix (p1MatC φVec d0 qStar) (Sum.elim q0 (0 : Fin K → ℂ))))
    (hGd : IsUnit (gramMatrix (Matrix.circulant (rationalSpikeModel N Γ (pronyNodes τ τs))))) :
    let u := pronyNodes τ τs
    let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
    let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
    let pStar := α • vecOfPoly K (pPolyOfNodes N Γ u)
    let dTrue := rationalSpikeModel N Γ u
    p1KktUpdate φVec g q0 qStar = (qStar, pStar) ∧
      parsevalInner q0 qStar = 1 ∧
      evalRatioVec pStar qStar = dTrue ∧
      extractDelays τ u = τs ∧
      extractAmplitudes N pStar qStar u = Γ ∧
      reconstructSpikeSignal N τ pStar qStar u = dTrue ∧
      p2LeastSquaresUpdate (reconstructSpikeSignal N τ pStar qStar u) g = φVec ∧
      globalObjective g φVec (reconstructSpikeSignal N τ pStar qStar u) = 0 := by
  set u := pronyNodes τ τs
  set α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
  set qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
  set pStar := α • vecOfPoly K (pPolyOfNodes N Γ u)
  set dTrue := rationalSpikeModel N Γ u
  have hα : α ≠ 0 := inv_ne_zero hq0
  have ⟨hpolyQ, hpolyP, _, hτ_rec, hΓ_rec, hd_rec⟩ :=
    extractParams_eq_true hK hN hτ hIco hinj Γ hgrid hα
  have hratio : evalRatioVec pStar qStar = dTrue := by
    ext n; rw [evalRatioVec_def]; dsimp only
    rw [← eval_polyOfVec pStar, ← eval_polyOfVec qStar, hpolyP, hpolyQ,
      Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hα, ← rationalSpikeModel_eq_eval_div Γ u n (fun k ↦ hden k n)]
  have hqStar_ne : ∀ n : Fin N, evalPolyVec qStar (xi N n.val) ≠ 0 := fun n h0 ↦ by
    rw [← eval_polyOfVec, hpolyQ, Polynomial.eval_smul, smul_eq_mul, mul_eq_zero,
      or_iff_right hα, qPolyOfNodes_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, _, hk⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hk
    exact hden k n hk
  have hd0 : p1InitialEstimate φVec g = dTrue :=
    ((p1InitialEstimate_isLeastSquares φVec g hGφ).2.2.2 dTrue (by
      rw [(globalObjective_eq_zero_iff g φVec dTrue).mpr hsig.symm]
      exact globalObjective_nonneg g φVec _)).symm
  have hres0 : p1Residual φVec g (p1InitialEstimate φVec g) = 0 := by
    rw [p1Residual_def, hd0, ← circConv_def, ← hsig, sub_self]
  have hpars : parsevalInner q0 qStar = 1 := by
    rw [parsevalInner_eq_dotProduct]
    have h1 : (∑ i : Fin (K + 1), star (q0 i) * qStar i) =
        α * ∑ i : Fin (K + 1), star (q0 i) * vecOfPoly (K + 1) (qPolyOfNodes u) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [qStar]; rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, ← parsevalInner_eq_dotProduct, inv_mul_cancel₀ hq0]
  have hC0 : p1MatC φVec (p1InitialEstimate φVec g) qStar *ᵥ Sum.elim qStar pStar = 0 := by
    have hlin := p1Linear_eq_ratio_of_self φVec g (p1InitialEstimate φVec g) qStar pStar hqStar_ne
    have hfun_eq : (fun n : Fin N ↦ evalPolyVec pStar (xi N n.val) /
        evalPolyVec qStar (xi N n.val)) = dTrue := hratio
    rw [hfun_eq, ← hsig, sub_self] at hlin
    have hsub0 : p1MatA φVec (p1InitialEstimate φVec g) qStar *ᵥ qStar -
        p1MatB φVec qStar *ᵥ pStar = 0 := by
      have hlin' : p1Residual φVec g (p1InitialEstimate φVec g) +
          (p1MatA φVec (p1InitialEstimate φVec g) qStar *ᵥ qStar -
            p1MatB φVec qStar *ᵥ pStar) = 0 := by rwa [← add_sub_assoc]
      simpa [hres0] using hlin'
    have hmul := p1MatC_mulVec_eq φVec (p1InitialEstimate φVec g) qStar qStar pStar
    rw [hsub0] at hmul; exact neg_eq_zero.mp hmul
  have hkkt_fp : p1KktUpdate φVec g q0 qStar = (qStar, pStar) := by
    rw [p1KktUpdate_def]; dsimp only
    set C := p1MatC φVec (p1InitialEstimate φVec g) qStar
    set sol := (kktMatrix C (Sum.elim q0 (0 : Fin K → ℂ)))⁻¹ *ᵥ
      kktRhs C (p1Residual φVec g (p1InitialEstimate φVec g))
    have hopt := (p1_kkt_optimality φVec g (p1InitialEstimate φVec g) qStar q0 hUkkt).2.2
      qStar pStar hpars
    have hle : ∑ m : Fin N, ‖p1Residual φVec g (p1InitialEstimate φVec g) m +
        (p1MatA φVec (p1InitialEstimate φVec g) qStar *ᵥ qStar -
          p1MatB φVec qStar *ᵥ pStar) m‖ ^ 2 ≤
        ∑ m : Fin N, ‖p1Residual φVec g (p1InitialEstimate φVec g) m +
          (p1MatA φVec (p1InitialEstimate φVec g) qStar *ᵥ (sol ∘ Sum.inl ∘ Sum.inl) -
            p1MatB φVec qStar *ᵥ (sol ∘ Sum.inl ∘ Sum.inr)) m‖ ^ 2 := by
      rw [← p1MatC_objective_eq, ← p1MatC_objective_eq, hres0, hC0]
      simp only [Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨hq_eq, hp_eq⟩ := hopt hle
    exact Prod.ext hq_eq.symm hp_eq.symm
  have hP2_rec : p2LeastSquaresUpdate (reconstructSpikeSignal N τ pStar qStar u) g = φVec := by
    rw [hd_rec]
    exact ((p2LeastSquaresUpdate_isLeastSquares dTrue g hGd).2.2.2.2 φVec (by
      rw [(globalObjective_eq_zero_iff g φVec dTrue).mpr hsig.symm]
      exact globalObjective_nonneg g _ _)).symm
  have hobj0 : globalObjective g φVec (reconstructSpikeSignal N τ pStar qStar u) = 0 := by
    rw [hd_rec, globalObjective_eq_zero_iff]; exact hsig.symm
  exact ⟨hkkt_fp, hpars, hratio, hτ_rec, hΓ_rec, hd_rec, hP2_rec, hobj0⟩

/-- **Noiseless Exact Fixed-Point Recovery Theorem (One-Sided Kernel)**:
Under `HasOneSidedFourierSeries hτ φ N`, distinct delays `τs` in `[0, τ)`, off-grid Prony nodes,
invertible kernel Gram matrix, and non-orthogonal initialization `parsevalInner q0 qTrue ≠ 0`
with nonsingular KKT saddle-point matrix, `(qStar, pStar)` is an exact fixed point of
`p1KktUpdate`, parameter extraction recovers `(τs, Γ)` identically, P2 recovers `φVec`, and
`runBlindToFOp` from the fixed point terminates with zero residual. -/
theorem blindToF_oneSided_fixed_point_recovery {K N : ℕ} {T τ : ℝ} {hτ : 0 < τ}
    (hK : 0 < K) (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ}
    (hIco : ∀ k : Fin K, τs k ∈ Set.Ico 0 τ) (hinj : Function.Injective τs)
    (hφ : HasOneSidedFourierSeries hτ φ N)
    (hgrid : ∀ k : Fin K, (pronyNodes τ τs k) ^ N ≠ 1)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0)
    (hGφ : IsUnit (gramMatrix (Matrix.circulant (fun n : Fin N ↦ φ ((n.val : ℝ) * T)))))
    (q0 : Fin (K + 1) → ℂ)
    (hq0 : parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes (pronyNodes τ τs))) ≠ 0)
    (hUkkt :
      let u := pronyNodes τ τs
      let φVec : Fin N → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
      let g := tofSampleVec N Γ τs φ T
      let d0 := p1InitialEstimate φVec g
      let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
      let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
      IsUnit (kktMatrix (p1MatC φVec d0 qStar) (Sum.elim q0 (0 : Fin K → ℂ))))
    (hGd : IsUnit (gramMatrix (Matrix.circulant (rationalSpikeModel N Γ (pronyNodes τ τs))))) :
    let u := pronyNodes τ τs
    let φVec : Fin N → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
    let g := tofSampleVec N Γ τs φ T
    let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
    let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
    let pStar := α • vecOfPoly K (pPolyOfNodes N Γ u)
    let dTrue := rationalSpikeModel N Γ u
    p1KktUpdate φVec g q0 qStar = (qStar, pStar) ∧
      parsevalInner q0 qStar = 1 ∧
      evalRatioVec pStar qStar = dTrue ∧
      extractDelays τ u = τs ∧
      extractAmplitudes N pStar qStar u = Γ ∧
      reconstructSpikeSignal N τ pStar qStar u = dTrue ∧
      p2LeastSquaresUpdate (reconstructSpikeSignal N τ pStar qStar u) g = φVec ∧
      globalObjective g φVec (reconstructSpikeSignal N τ pStar qStar u) = 0 ∧
      (∀ (σ : ℝ) (jmax lmax : ℕ), 0 ≤ σ → 1 ≤ lmax →
        let stInit : BlindToFState N K :=
          { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := false }
        let res := runBlindToFOp g q0 σ jmax lmax stInit
        res.terminated = true ∧ stoppingCriterion g res.phi res.d σ ∧
          res.phi = φVec ∧ res.d = dTrue) := by
  classical
  set u := pronyNodes τ τs
  set φVec : Fin N → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
  set g := tofSampleVec N Γ τs φ T
  set α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
  set qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
  set pStar := α • vecOfPoly K (pPolyOfNodes N Γ u)
  set dTrue := rationalSpikeModel N Γ u
  have hsig : g = circConv φVec dTrue := signal_model_one_sided_eq hN hT hτN hφ hden
  obtain ⟨hkkt_fp, hpars, hratio, hτ_rec, hΓ_rec, hd_rec, hP2_rec, hobj0⟩ :=
    kkt_fixed_point_core hK hN hτ hIco hinj Γ φVec g hgrid hden hsig hGφ q0 hq0 hUkkt hGd
  refine ⟨hkkt_fp, hpars, hratio, hτ_rec, hΓ_rec, hd_rec, hP2_rec, hobj0,
    fun σ jmax lmax hσ hl ↦ ?_⟩
  set stInit : BlindToFState N K :=
    { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := false }
  have hp1_inv : ∀ j : ℕ,
      let st1 := runP1Inner g q0 σ j stInit
      st1.phi = φVec ∧ st1.d = dTrue ∧ st1.q = qStar ∧ st1.p = pStar := fun j ↦ by
    induction j with
    | zero => rw [runP1Inner_zero]; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      rw [runP1Inner_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, stInit] at ih ⊢
      have hupd : { stInit with
          d := evalRatioVec (p1KktUpdate φVec g q0 qStar).2 (p1KktUpdate φVec g q0 qStar).1,
          q := (p1KktUpdate φVec g q0 qStar).1,
          p := (p1KktUpdate φVec g q0 qStar).2,
          terminated := if stoppingCriterion g φVec
            (evalRatioVec (p1KktUpdate φVec g q0 qStar).2 (p1KktUpdate φVec g q0 qStar).1) σ
            then true else false } =
          { stInit with terminated := if stoppingCriterion g φVec dTrue σ then true else false } :=
        by rw [hkkt_fp, hratio]
      rw [hupd]
      by_cases hstop : stoppingCriterion g φVec dTrue σ
      · simp only [hstop, ↓reduceIte]
        cases j with
        | zero => rw [runP1Inner_zero]; exact ⟨rfl, rfl, rfl, rfl⟩
        | succ j' => rw [runP1Inner_succ]; simp only [↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hstop, ↓reduceIte]; exact ih
  obtain ⟨hphi1, hd1, hq1, hp1⟩ := hp1_inv jmax
  set st1 := runP1Inner g q0 σ jmax stInit
  have hp2_step : p2OuterStep g σ st1 =
      { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := true } := by
    rw [p2OuterStep_def]
    by_cases ht1 : st1.terminated = true
    · simp only [ht1, ↓reduceIte]
      change BlindToFState.mk st1.phi st1.d st1.q st1.p st1.terminated = _
      rw [hphi1, hd1, hq1, hp1, ht1]
    · rw [Bool.eq_false_iff.mpr ht1]
      have hP2_1 : p2LeastSquaresUpdate dTrue g = φVec := by simpa [hd_rec] using hP2_rec
      have hstop1 : stoppingCriterion g φVec dTrue σ := by
        rw [stoppingCriterion_iff_sq,
          (globalObjective_eq_zero_iff g φVec dTrue).mpr hsig.symm]
        exact ⟨hσ, sq_nonneg σ⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hd1, hq1, hp1, hP2_1, hstop1]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hterm_const : ∀ m : ℕ,
      runBlindToFOp g q0 σ jmax m
        { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := true } =
        { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := true } := fun m ↦ by
    cases m with
    | zero => rw [runBlindToFOp_zero]
    | succ m => rw [runBlindToFOp_succ]; simp
  have hst0_nt : stInit.terminated = false := rfl
  dsimp only
  rw [runBlindToFOp_succ, hst0_nt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show runP1Inner g q0 σ jmax stInit = st1 from rfl, hp2_step, hterm_const l]
  refine ⟨rfl, ?_, rfl, rfl⟩
  rw [stoppingCriterion_iff_sq, (globalObjective_eq_zero_iff g φVec dTrue).mpr hsig.symm]
  exact ⟨hσ, sq_nonneg σ⟩

/-- **Bandlimited Nyquist Corollary via Demodulation**: for a bandlimited kernel
`HasBandlimitedFourierSeries hτ φ L` with symmetric DFT window `{-M, ..., N - 1 - M}` covering
`[-L, L]`, applying the rational recovery pipeline to the demodulated pair `(φ_mod, g_mod)`
recovers `τs`, modulated amplitudes `Γ k * u_k^(-M)` (hence `Γ` upon multiplying by `u_k^M`),
and kernel `φ_mod` (hence `φ(n * T) = xi N (-M * n) * φ_mod n`). -/
theorem blindToF_bandlimited_fixed_point_recovery {K N L : ℕ} {T τ : ℝ} {hτ : 0 < τ}
    (hK : 0 < K) (hN : 0 < N) (hT : 0 < T) (hτN : τ = (N : ℝ) * T)
    {Γ : Fin K → ℂ} {τs : Fin K → ℝ} {φ : ℝ → ℂ} (M : ℤ)
    (hIco : ∀ k : Fin K, τs k ∈ Set.Ico 0 τ) (hinj : Function.Injective τs)
    (hφ : HasBandlimitedFourierSeries hτ φ L)
    (hM : (L : ℤ) ≤ M ∧ (L : ℤ) ≤ (N : ℤ) - 1 - M)
    (hgrid : ∀ k : Fin K, (pronyNodes τ τs k) ^ N ≠ 1)
    (hden : ∀ (k : Fin K) (n : Fin N), 1 - pronyNodes τ τs k * xi N n.val ≠ 0)
    (hGφ : IsUnit (gramMatrix (Matrix.circulant
      (fun n : Fin N ↦ xi N (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)))))
    (q0 : Fin (K + 1) → ℂ)
    (hq0 : parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes (pronyNodes τ τs))) ≠ 0)
    (hUkkt :
      let u := pronyNodes τ τs
      let φMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)
      let gMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * tofSampleVec N Γ τs φ T n
      let d0 := p1InitialEstimate φMod gMod
      let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
      let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
      IsUnit (kktMatrix (p1MatC φMod d0 qStar) (Sum.elim q0 (0 : Fin K → ℂ))))
    (hGd : IsUnit (gramMatrix (Matrix.circulant
      (rationalSpikeModel N (fun k ↦ Γ k * pronyNodes τ τs k ^ (-M)) (pronyNodes τ τs))))) :
    let u := pronyNodes τ τs
    let φMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)
    let gMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * tofSampleVec N Γ τs φ T n
    let ΓMod : Fin K → ℂ := fun k ↦ Γ k * u k ^ (-M)
    let α := (parsevalInner q0 (vecOfPoly (K + 1) (qPolyOfNodes u)))⁻¹
    let qStar := α • vecOfPoly (K + 1) (qPolyOfNodes u)
    let pStar := α • vecOfPoly K (pPolyOfNodes N ΓMod u)
    p1KktUpdate φMod gMod q0 qStar = (qStar, pStar) ∧
      extractDelays τ u = τs ∧
      (fun k : Fin K ↦ extractAmplitudes N pStar qStar u k * u k ^ M) = Γ ∧
      (fun n : Fin N ↦ xi N (-M * (n.val : ℤ)) *
        p2LeastSquaresUpdate (reconstructSpikeSignal N τ pStar qStar u) gMod n) =
        (fun n : Fin N ↦ φ ((n.val : ℝ) * T)) := by
  set u := pronyNodes τ τs
  set φMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)
  set gMod : Fin N → ℂ := fun n ↦ xi N (M * (n.val : ℤ)) * tofSampleVec N Γ τs φ T n
  set ΓMod : Fin K → ℂ := fun k ↦ Γ k * u k ^ (-M)
  have hsig : gMod = circConv φMod (rationalSpikeModel N ΓMod u) :=
    demodulated_signal_model_eq M hN hT hτN hφ hM hden
  obtain ⟨hkkt_fp, _, _, hτ_rec, hΓ_rec, _, hP2_rec, _⟩ :=
    kkt_fixed_point_core hK hN hτ hIco hinj ΓMod φMod gMod hgrid hden hsig hGφ q0 hq0 hUkkt hGd
  refine ⟨hkkt_fp, hτ_rec, ?_, ?_⟩
  · ext k; rw [congrFun hΓ_rec k]; dsimp only [ΓMod, u]
    have huk : pronyNodes τ τs k ≠ 0 := by rw [pronyNodes_apply]; exact Complex.exp_ne_zero _
    rw [mul_assoc, ← zpow_add₀ huk, neg_add_cancel, zpow_zero, mul_one]
  · ext n; rw [congrFun hP2_rec n]; dsimp only [φMod]
    rw [← mul_assoc, ← xi_add', show -M * (n.val : ℤ) + M * (n.val : ℤ) = 0 by ring,
      xi_zero, one_mul]

end Papers.arxiv_2411_00893
