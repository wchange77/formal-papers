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

public import Papers.arxiv_2411_00893.Algorithm
public import Papers.arxiv_2411_00893.Defs
public import Papers.arxiv_2411_00893.Optimization
public import Papers.arxiv_2411_00893.PronyRecovery
public import Papers.arxiv_2411_00893.SignalModel

/-!
# End-to-End Physical Non-Vacuity Witness for Blind Time-of-Flight Recovery

Formalization of the joint non-vacuity and KKT saddle-point invertibility witness for `N = 3`,
`K = 1`, `L = 1`, `M = 1`, `T = 1`, `τ = 3` in `arXiv:2411.00893v1` (Ruiming Guo and Ayush
Bhandari, *Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown
Kernels*), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `kktMatrix_isUnit_of_one_spike_three`: Sufficient spectral/rational criterion proving
  invertibility of the KKT saddle-point matrix `kktMatrix (p1MatC φVec d0 qStar) (Sum.elim q0 0)`
  in the `N = 3, K = 1` case.
* `algorithm_end_to_end_nonvacuous`: Joint physical witness using the real `C^∞` bandlimited
  kernel `φ t = 2 + Real.cos (2π t / 3)`, positive real spike reflectivity `Γ = ![2]`, off-grid
  delay `τs = ![3 / 2]` at the principal-log boundary `τ / 2`, zero-phase initialization, exact
  parameter/kernel recovery via `blindToF_bandlimited_fixed_point_recovery`, physical depth
  inversion, and zero-MSE `runBlindToFOp` termination.
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate ContDiff Matrix Polynomial Real
open Complex

private lemma xi_add_witness (N : ℕ) (a b : ℤ) : xi N (a + b) = xi N a * xi N b := by
  rw [xi_def, xi_def, xi_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma xi_mul_nat_witness (N : ℕ) (n : ℕ) (m : ℤ) : xi N ((n : ℤ) * m) = (xi N m) ^ n := by
  rw [xi_def, xi_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma xi_three_pow (n : Fin 3) : (xi 3 (n.val : ℤ)) ^ 3 = 1 := by
  rw [← xi_mul_nat_witness, xi_def]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((3 : ℕ) : ℤ) * (n.val : ℤ) : ℤ) / ((3 : ℕ) : ℂ) =
      (n.val : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (n.val : ℤ)

private lemma xi_three_one_ne_one : xi 3 (1 : ℤ) ≠ 1 := by
  intro heq
  have h1 := congrArg Complex.re heq
  rw [xi_def] at h1
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h1
  have hval : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  linarith

private lemma xi_three_eq_one_iff (m : ℤ) : xi 3 m = 1 ↔ (3 : ℤ) ∣ m := by
  rw [xi_def, Complex.exp_eq_one_iff]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdiv : (m : ℂ) / (3 : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI <| by
      calc (m : ℂ) / (3 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((3 : ℕ) : ℂ) := by push_cast; ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    exact_mod_cast ((div_eq_iff (by norm_num : (3 : ℂ) ≠ 0)).mp hdiv).trans (mul_comm _ _)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; field_simp⟩

private lemma sum_xi_three_eq (m : ℤ) :
    ∑ n : Fin 3, xi 3 ((n.val : ℤ) * m) = if (3 : ℤ) ∣ m then (3 : ℂ) else 0 := by
  simp_rw [xi_mul_nat_witness]
  by_cases hdvd : (3 : ℤ) ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    simp [(xi_three_eq_one_iff m).mpr hdvd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    have hne1 : xi 3 m ≠ 1 := fun h ↦ hdvd ((xi_three_eq_one_iff m).mp h)
    have hpow : (xi 3 m) ^ 3 = 1 := by
      rw [← xi_mul_nat_witness]; exact (xi_three_eq_one_iff _).mpr ⟨m, rfl⟩
    have hgeom := geom_sum_mul (xi 3 m) 3
    rw [hpow, sub_self] at hgeom
    have hsum0 : ∑ i ∈ Finset.range 3, (xi 3 m) ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    rwa [← Fin.sum_univ_eq_sum_range] at hsum0

private lemma real_cos_three_eq_exp_sum (t : ℝ) :
    ((Real.cos (2 * Real.pi * t / 3) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / (3 : ℂ)) +
      (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / (3 : ℂ)) := by
  rw [Complex.ofReal_cos,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / (3 : ℂ) =
        (2 * (Real.pi : ℂ) * (t : ℂ) / 3) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / (3 : ℂ) =
        -(2 * (Real.pi : ℂ) * (t : ℂ) / 3) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

private lemma witness_phi_fourierCoeff (hτ : (0 : ℝ) < 3) :
    let φ : ℝ → ℂ := fun t ↦ ((2 + Real.cos (2 * Real.pi * t / 3) : ℝ) : ℂ)
    ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, (φ t).im = 0) ∧ HasBandlimitedFourierSeries hτ φ 1 := by
  intro φ
  have hsmooth : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (Real.contDiff_cos.comp (by fun_prop)))
  have him : ∀ t : ℝ, (φ t).im = 0 := fun t ↦ Complex.ofReal_im _
  have hcont : Continuous φ := hsmooth.continuous
  have hper : Function.Periodic φ 3 := fun t ↦ by
    dsimp [φ]; congr 2
    rw [show 2 * Real.pi * (t + 3) / 3 = 2 * Real.pi * t / 3 + 2 * Real.pi by ring]
    exact Real.cos_periodic _
  have : Fact ((0 : ℝ) < 3) := ⟨hτ⟩
  let f : C(AddCircle (3 : ℝ), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  let c : ℤ → ℂ := fun m ↦ if m = 0 then 2 else if m = 1 ∨ m = -1 then (1 / 2 : ℂ) else 0
  have heq : ∀ t : ℝ, φ t = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), c m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (3 : ℂ)) := fun t ↦ by
    rw [Finset.sum_insert (by norm_num : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    have hc1 : c (-1) = 1 / 2 := by simp [c]
    have hc0 : c 0 = 2 := by simp [c]
    have hc2 : c 1 = 1 / 2 := by simp [c]
    rw [hc1, hc0, hc2]; dsimp [φ]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    rw [Complex.ofReal_add, Complex.ofReal_ofNat, real_cos_three_eq_exp_sum]; ring
  have hsum : ∀ x : AddCircle (3 : ℝ), HasSum (fun k : ℤ ↦ fourier k x • c k) (f x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      change HasSum (fun k : ℤ ↦ fourier k (t : AddCircle (3 : ℝ)) • c k) (φ t)
      have hs : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), fourier k (t : AddCircle (3 : ℝ)) • c k = φ t := by
        rw [heq t]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, mul_comm, fourier_coe_apply]; push_cast; rfl
      rw [← hs]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, hk.1, hk.2.1, hk.2.2]
  have hcoeff : ∀ m : ℤ, fourierSeriesCoeff hτ φ m = c m := fun m ↦ by
    rw [← congrFun (fourierCoeff_eq_of_hasSum hsum) m, fourierSeriesCoeff_def,
      fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral f m 0]
    simp only [sub_zero, zero_add, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    simp only [fourier_coe_apply, sub_zero]
    change _ = _ * hper.lift (x : AddCircle (3 : ℝ))
    rw [Function.Periodic.lift_coe]
  refine ⟨hsmooth, him, ?_⟩
  rw [hasBandlimitedFourierSeries_iff]
  refine ⟨hcont, hper, fun m hm ↦ ?_⟩
  rw [hcoeff m, lt_abs] at *
  have hne : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := by omega
  simp [c, hne.1, hne.2.1, hne.2.2]

private lemma runBlindToFOp_fixed_point_stop {N K : ℕ} (g φVec dTrue : Fin N → ℂ)
    (q0 qStar : Fin (K + 1) → ℂ) (pStar : Fin K → ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (jmax lmax : ℕ) (hl : 1 ≤ lmax)
    (hkkt_fp : p1KktUpdate φVec g q0 qStar = (qStar, pStar))
    (hratio : evalRatioVec pStar qStar = dTrue)
    (hP2 : p2LeastSquaresUpdate dTrue g = φVec)
    (hsig : circConv φVec dTrue = g) :
    let stInit : BlindToFState N K :=
      { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := false }
    let res := runBlindToFOp g q0 σ jmax lmax stInit
    res.terminated = true ∧ stoppingCriterion g res.phi res.d σ ∧
      res.phi = φVec ∧ res.d = dTrue := by
  classical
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
      have hd_upd : evalRatioVec (p1KktUpdate φVec g q0 qStar).2
          (p1KktUpdate φVec g q0 qStar).1 = dTrue := by rw [hkkt_fp, hratio]
      by_cases hstop : stoppingCriterion g φVec dTrue σ
      · have hstop_upd : stoppingCriterion g φVec
            (evalRatioVec (p1KktUpdate φVec g q0 qStar).2
              (p1KktUpdate φVec g q0 qStar).1) σ := by rwa [hkkt_fp, hratio]
        have hterm_t : @ite Bool (stoppingCriterion g φVec
            (evalRatioVec (p1KktUpdate φVec g q0 qStar).2 (p1KktUpdate φVec g q0 qStar).1) σ)
            (Classical.propDecidable _) true false = true :=
          ite_eq_left_iff.mpr fun h ↦ absurd hstop_upd h
        rw [hterm_t, hd_upd, hkkt_fp]
        cases j with
        | zero => rw [runP1Inner_zero]; exact ⟨rfl, rfl, rfl, rfl⟩
        | succ j' => rw [runP1Inner_succ]; simp only [↓reduceIte, and_self]
      · have hnot_upd : ¬ stoppingCriterion g φVec
            (evalRatioVec (p1KktUpdate φVec g q0 qStar).2
              (p1KktUpdate φVec g q0 qStar).1) σ := by rwa [hkkt_fp, hratio]
        have hterm_f : @ite Bool (stoppingCriterion g φVec
            (evalRatioVec (p1KktUpdate φVec g q0 qStar).2 (p1KktUpdate φVec g q0 qStar).1) σ)
            (Classical.propDecidable _) true false = false :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_upd
        rw [hterm_f, hd_upd, hkkt_fp]
        exact ih
  obtain ⟨hphi1, hd1, hq1, hp1⟩ := hp1_inv jmax
  set st1 := runP1Inner g q0 σ jmax stInit
  have hstop_true : stoppingCriterion g φVec dTrue σ := by
    rw [stoppingCriterion_iff_sq, (globalObjective_eq_zero_iff g φVec dTrue).mpr hsig]
    exact ⟨hσ, sq_nonneg σ⟩
  have hp2_step : p2OuterStep g σ st1 =
      { phi := φVec, d := dTrue, q := qStar, p := pStar, terminated := true } := by
    rw [p2OuterStep_def]
    by_cases ht1 : st1.terminated = true
    · simp only [ht1, ↓reduceIte]
      change BlindToFState.mk st1.phi st1.d st1.q st1.p st1.terminated = _
      rw [hphi1, hd1, hq1, hp1, ht1]
    · rw [Bool.eq_false_iff.mpr ht1]
      simp only [Bool.false_eq_true, ↓reduceIte, hd1, hq1, hp1, hP2, hstop_true]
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
  exact ⟨rfl, hstop_true, rfl, rfl⟩

/-- For `N = 3, K = 1`, if `Matrix.circulant φVec` is invertible, `d0 = pStar / qStar` on the
3 DFT nodes with `pStar 0 ≠ 0`, `qStar` vanishes nowhere on the 3 DFT nodes, `q0 ≠ 0`, and
`parsevalInner q0 qStar = 1`, then the P1 KKT saddle-point matrix
`kktMatrix (p1MatC φVec d0 qStar) (Sum.elim q0 (0 : Fin 1 → ℂ))` is invertible. -/
theorem kktMatrix_isUnit_of_one_spike_three (φVec d0 : Fin 3 → ℂ)
    (qStar q0 : Fin 2 → ℂ) (pStar : Fin 1 → ℂ)
    (hTφ : IsUnit (Matrix.circulant φVec))
    (hqStar_ne : ∀ n : Fin 3, evalPolyVec qStar (xi 3 n.val) ≠ 0)
    (hd0 : ∀ n : Fin 3, d0 n = evalPolyVec pStar (xi 3 n.val) / evalPolyVec qStar (xi 3 n.val))
    (hpStar0 : pStar 0 ≠ 0) (hq0_ne : q0 ≠ 0) (hq0_dot : parsevalInner q0 qStar = 1) :
    IsUnit (kktMatrix (p1MatC φVec d0 qStar) (Sum.elim q0 (0 : Fin 1 → ℂ))) := by
  let C := p1MatC φVec d0 qStar
  let g0 : Fin 3 → ℂ := Matrix.circulant φVec *ᵥ d0
  have hres0 : p1Residual φVec g0 d0 = 0 := by rw [p1Residual_def, sub_self]
  rw [isUnit_kktMatrix_iff]
  refine ⟨fun hx ↦ hq0_ne (funext fun i ↦ by
    have hi := congrFun hx (Sum.inl i)
    simp only [Sum.elim_inl, Pi.zero_apply] at hi
    exact hi), fun v hCv horth ↦ ?_⟩
  let q' : Fin 2 → ℂ := v ∘ Sum.inl
  let p' : Fin 1 → ℂ := v ∘ Sum.inr
  have hv_eq : v = Sum.elim q' p' := by ext i; rcases i with i | i <;> rfl
  rw [hv_eq] at hCv horth
  have hneg : p1MatA φVec d0 qStar *ᵥ q' - p1MatB φVec qStar *ᵥ p' = 0 := by
    have hmul := p1MatC_mulVec_eq φVec d0 qStar q' p'
    rw [show p1MatC φVec d0 qStar = C from rfl, hCv, neg_zero] at hmul
    exact hmul.symm
  have hcirc_v : Matrix.circulant φVec *ᵥ (fun n ↦
      (d0 n * evalPolyVec q' (xi 3 n.val) - evalPolyVec p' (xi 3 n.val)) /
        evalPolyVec qStar (xi 3 n.val)) = 0 := by
    ext m
    have hm := p1Linear_residual_eq φVec g0 d0 qStar q' p' m
    rw [congrFun hneg m, Pi.zero_apply, add_zero, hres0, Pi.zero_apply, zero_add] at hm
    simpa [Matrix.mulVec, dotProduct] using hm.symm
  have hratio0 := congrArg ((Matrix.circulant φVec)⁻¹ *ᵥ ·) hcirc_v
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTφ),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hratio0
  have hpoly0 : ∀ n : Fin 3,
      evalPolyVec pStar (xi 3 n.val) * evalPolyVec q' (xi 3 n.val) -
        evalPolyVec p' (xi 3 n.val) * evalPolyVec qStar (xi 3 n.val) = 0 := fun n ↦ by
    have hn := congrFun hratio0 n
    rw [Pi.zero_apply, hd0 n] at hn
    have h1 := (div_eq_zero_iff.mp hn).resolve_right (hqStar_ne n)
    have h2 := congrArg (· * evalPolyVec qStar (xi 3 n.val)) h1
    rwa [sub_mul, mul_right_comm, div_mul_cancel₀ _ (hqStar_ne n), zero_mul] at h2
  let c : ℂ := p' 0 / pStar 0
  have hp'0_eq : p' 0 = c * pStar 0 := (div_mul_cancel₀ (p' 0) hpStar0).symm
  have hn0 := hpoly0 0
  have hn1 := hpoly0 1
  simp only [Fin.val_zero, Nat.cast_zero, xi_zero, Fin.val_one, Nat.cast_one, evalPolyVec_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, pow_zero, pow_one, mul_one, hp'0_eq] at hn0 hn1
  have h0 : q' 0 + q' 1 - c * (qStar 0 + qStar 1) = 0 :=
    (mul_eq_zero.mp (by linear_combination hn0)).resolve_left hpStar0
  have h1 : q' 0 + q' 1 * xi 3 1 - c * (qStar 0 + qStar 1 * xi 3 1) = 0 :=
    (mul_eq_zero.mp (by linear_combination hn1)).resolve_left hpStar0
  have hq'1 : q' 1 = c * qStar 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    calc (q' 1 - c * qStar 1) * (xi 3 1 - 1) =
          (q' 0 + q' 1 * xi 3 1 - c * (qStar 0 + qStar 1 * xi 3 1)) -
            (q' 0 + q' 1 - c * (qStar 0 + qStar 1)) := by ring
      _ = 0 := by rw [h1, h0, sub_self])).resolve_right (sub_ne_zero.mpr xi_three_one_ne_one))
  have hq'0 : q' 0 = c * qStar 0 := sub_eq_zero.mp (by
    calc q' 0 - c * qStar 0
        = (q' 0 + q' 1 - c * (qStar 0 + qStar 1)) - (q' 1 - c * qStar 1) := by ring
      _ = 0 := by rw [h0, hq'1, sub_self]; ring)
  have hq_dot : star (q0 0) * qStar 0 + star (q0 1) * qStar 1 = 1 := by
    have hdot := hq0_dot
    rwa [parsevalInner_eq_dotProduct, Fin.sum_univ_two] at hdot
  have horth_q : star (q0 0) * q' 0 + star (q0 1) * q' 1 = 0 := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using horth
  have hc0 : c = 0 := by
    have hsum_c : c * (star (q0 0) * qStar 0 + star (q0 1) * qStar 1) = 0 := by
      calc c * (star (q0 0) * qStar 0 + star (q0 1) * qStar 1)
          = star (q0 0) * (c * qStar 0) + star (q0 1) * (c * qStar 1) := by ring
        _ = star (q0 0) * q' 0 + star (q0 1) * q' 1 := by rw [← hq'0, ← hq'1]
        _ = 0 := horth_q
    rwa [hq_dot, mul_one] at hsum_c
  have hp' : p' = 0 := funext fun k ↦ by fin_cases k; simp [hp'0_eq, hc0]
  have hq' : q' = 0 := funext fun k ↦ by fin_cases k <;> simp [hq'0, hq'1, hc0]
  rw [hv_eq, hq', hp']
  ext i; rcases i with i | i <;> rfl

/-- **End-to-End Physical Non-Vacuity Witness** (`N = 3, K = 1, L = 1, T = 1, τ = 3, M = 1`):
exhibits a genuine smooth real bandlimited kernel `φ t = 2 + Real.cos (2π t / 3)`, positive real
reflectivity `Γ = ![2]`, off-grid delay `τs = ![3 / 2]` at `τ / 2`, zero-phase initialization
`q0 = ![1, 0]`, jointly verifying every hypothesis of `blindToF_bandlimited_fixed_point_recovery`,
KKT saddle-point invertibility via `kktMatrix_isUnit_of_one_spike_three`, exact recovery of
`τs`, `Γ`, `φVec`, physical target depth via `depthFromDelay`, and `runBlindToFOp` termination
with zero MSE. -/
theorem algorithm_end_to_end_nonvacuous :
    ∃ (T τ : ℝ) (hτ : 0 < τ) (Γ : Fin 1 → ℂ) (τs : Fin 1 → ℝ) (φ : ℝ → ℂ) (M : ℤ)
      (q0 : Fin 2 → ℂ),
      let u := pronyNodes τ τs
      let φVec : Fin 3 → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
      let g := tofSampleVec 3 Γ τs φ T
      let φMod : Fin 3 → ℂ := fun n ↦ xi 3 (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)
      let gMod : Fin 3 → ℂ := fun n ↦ xi 3 (M * (n.val : ℤ)) * g n
      let ΓMod : Fin 1 → ℂ := fun k ↦ Γ k * u k ^ (-M)
      let α := (parsevalInner q0 (vecOfPoly 2 (qPolyOfNodes u)))⁻¹
      let qStar := α • vecOfPoly 2 (qPolyOfNodes u)
      let pStar := α • vecOfPoly 1 (pPolyOfNodes 3 ΓMod u)
      let dTrue := rationalSpikeModel 3 ΓMod u
      0 < T ∧ τ = (3 : ℝ) * T ∧
      ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, (φ t).im = 0) ∧
      HasBandlimitedFourierSeries hτ φ 1 ∧
      ((1 : ℤ) ≤ M ∧ (1 : ℤ) ≤ (3 : ℤ) - 1 - M) ∧
      (∀ k : Fin 1, τs k ∈ Set.Ico 0 τ) ∧ Function.Injective τs ∧
      (∀ k : Fin 1, (Γ k).im = 0 ∧ 0 < (Γ k).re) ∧
      (∀ k : Fin 1, (u k) ^ 3 ≠ 1) ∧
      (∀ (k : Fin 1) (n : Fin 3), 1 - u k * xi 3 n.val ≠ 0) ∧
      (∀ n : Fin 3, (g n).im = 0) ∧
      (fun n : Fin 3 ↦ (initKernelEstimate 0 g n : ℂ)) = g ∧
      IsUnit (gramMatrix (Matrix.circulant φMod)) ∧
      parsevalInner q0 (vecOfPoly 2 (qPolyOfNodes u)) ≠ 0 ∧
      IsUnit (kktMatrix (p1MatC φMod (p1InitialEstimate φMod gMod) qStar)
        (Sum.elim q0 (0 : Fin 1 → ℂ))) ∧
      IsUnit (gramMatrix (Matrix.circulant dTrue)) ∧
      gMod = circConv φMod dTrue ∧
      p1KktUpdate φMod gMod q0 qStar = (qStar, pStar) ∧
      extractDelays τ u = τs ∧
      (fun k : Fin 1 ↦ extractAmplitudes 3 pStar qStar u k * u k ^ M) = Γ ∧
      (fun n : Fin 3 ↦ xi 3 (-M * (n.val : ℤ)) *
        p2LeastSquaresUpdate (reconstructSpikeSignal 3 τ pStar qStar u) gMod n) = φVec ∧
      depthFromDelay 1 (extractDelays τ u 0) = depthFromDelay 1 (τs 0) ∧
      (let stInit : BlindToFState 3 1 :=
          { phi := φMod, d := dTrue, q := qStar, p := pStar, terminated := false }
       let res := runBlindToFOp gMod q0 0 2 1 stInit
       res.terminated = true ∧ stoppingCriterion gMod res.phi res.d 0 ∧
         mse gMod (circConv res.phi res.d) = 0 ∧ res.phi = φMod ∧ res.d = dTrue) := by
  let T : ℝ := 1
  let τ : ℝ := 3
  have hτ : 0 < τ := by norm_num
  let Γ : Fin 1 → ℂ := ![2]
  let τs : Fin 1 → ℝ := ![3 / 2]
  let φ : ℝ → ℂ := fun t ↦ ((2 + Real.cos (2 * Real.pi * t / 3) : ℝ) : ℂ)
  let M : ℤ := 1
  let q0 : Fin 2 → ℂ := ![1, 0]
  refine ⟨T, τ, hτ, Γ, τs, φ, M, q0, ?_⟩
  dsimp only
  set u := pronyNodes τ τs
  set φVec : Fin 3 → ℂ := fun n ↦ φ ((n.val : ℝ) * T)
  set g := tofSampleVec 3 Γ τs φ T
  set φMod : Fin 3 → ℂ := fun n ↦ xi 3 (M * (n.val : ℤ)) * φ ((n.val : ℝ) * T)
  set gMod : Fin 3 → ℂ := fun n ↦ xi 3 (M * (n.val : ℤ)) * g n
  set ΓMod : Fin 1 → ℂ := fun k ↦ Γ k * u k ^ (-M)
  set α := (parsevalInner q0 (vecOfPoly 2 (qPolyOfNodes u)))⁻¹
  set qStar := α • vecOfPoly 2 (qPolyOfNodes u)
  set pStar := α • vecOfPoly 1 (pPolyOfNodes 3 ΓMod u)
  set dTrue := rationalSpikeModel 3 ΓMod u
  have hT : 0 < T := by norm_num
  have hτN : τ = (3 : ℝ) * T := by norm_num
  obtain ⟨hsmooth, him_φ, hband⟩ := witness_phi_fourierCoeff hτ
  have hM : (1 : ℤ) ≤ M ∧ (1 : ℤ) ≤ (3 : ℤ) - 1 - M := by dsimp [M]; omega
  have hIco : ∀ k : Fin 1, τs k ∈ Set.Ico 0 τ := fun k ↦ by
    fin_cases k; simp [τs, τ]; norm_num
  have hinj : Function.Injective τs := fun i j _ ↦ Subsingleton.elim i j
  have hΓ_pos : ∀ k : Fin 1, (Γ k).im = 0 ∧ 0 < (Γ k).re := fun k ↦ by
    fin_cases k; simp [Γ]
  have hu0 : u 0 = -1 := by
    have hτ0 : τs 0 = 3 / 2 := rfl
    dsimp [u, τ]; rw [pronyNodes_apply, hτ0]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (((3 / 2 : ℝ) : ℂ)) / ((3 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have huk : ∀ k : Fin 1, u k = -1 := fun k ↦ by fin_cases k; exact hu0
  have hgrid : ∀ k : Fin 1, (u k) ^ 3 ≠ 1 := fun k ↦ by
    rw [huk k]; norm_num
  have hden : ∀ (k : Fin 1) (n : Fin 3), 1 - u k * xi 3 n.val ≠ 0 := fun k n h0 ↦ by
    rw [huk k, neg_mul, sub_neg_eq_add, one_mul] at h0
    have hxi_neg : xi 3 (n.val : ℤ) = -1 := eq_neg_of_add_eq_zero_right h0
    have hpow := congrArg (· ^ 3) hxi_neg
    rw [xi_three_pow n] at hpow
    norm_num at hpow
  have hg_im : ∀ n : Fin 3, (g n).im = 0 := fun n ↦ by
    dsimp only [g]; rw [tofSampleVec_apply, Fin.sum_univ_one]
    have hG0 : Γ 0 = ((2 : ℝ) : ℂ) := by norm_num [Γ]
    rw [hG0]; dsimp only [φ]
    rw [← Complex.ofReal_mul, Complex.ofReal_im]
  have hinit0 : (fun n : Fin 3 ↦ (initKernelEstimate 0 g n : ℂ)) = g :=
    initKernelEstimate_zero_phase (by norm_num) g hg_im
  have hφ_sum : ∀ n : Fin 3, φMod n =
      (1 / 2 : ℂ) * 1 + 2 * xi 3 ((n.val : ℤ) * 1) +
        (1 / 2 : ℂ) * xi 3 ((n.val : ℤ) * 2) := fun n ↦ by
    dsimp only [φMod, φ, M, T]
    rw [Complex.ofReal_add, Complex.ofReal_ofNat, real_cos_three_eq_exp_sum]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        (((n.val : ℝ) * 1 : ℝ) : ℂ) / 3) = xi 3 ((n.val : ℤ) * 1) := by
      rw [xi_def]; congr 1; push_cast; ring
    have hneg1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) *
        (((n.val : ℝ) * 1 : ℝ) : ℂ) / 3) = xi 3 (-((n.val : ℤ) * 1)) := by
      rw [xi_def]; congr 1; push_cast; ring
    have hm1 : xi 3 (1 * (n.val : ℤ)) = xi 3 ((n.val : ℤ) * 1) := by congr 1; ring
    rw [h1, hneg1, hm1, mul_add, mul_add, ← mul_assoc _ (1 / 2 : ℂ),
      mul_comm (xi 3 ((n.val : ℤ) * 1)) (1 / 2 : ℂ), mul_assoc (1 / 2 : ℂ), ← xi_add_witness,
      ← mul_assoc _ (1 / 2 : ℂ), mul_comm (xi 3 ((n.val : ℤ) * 1)) (1 / 2 : ℂ),
      mul_assoc (1 / 2 : ℂ), ← xi_add_witness,
      show (n.val : ℤ) * 1 + -((n.val : ℤ) * 1) = 0 by ring,
      show (n.val : ℤ) * 1 + (n.val : ℤ) * 1 = (n.val : ℤ) * 2 by ring, xi_zero]
    ring
  have hdft_φ : ∀ l : Fin 3, dftVec φMod l ≠ 0 := fun l ↦ by
    rw [dftVec_apply]
    have hterm : ∀ n : Fin 3, φMod n * xi 3 (-((n.val : ℤ) * l.val)) =
        (1 / 2 : ℂ) * xi 3 ((n.val : ℤ) * (0 - (l.val : ℤ))) +
          2 * xi 3 ((n.val : ℤ) * (1 - (l.val : ℤ))) +
          (1 / 2 : ℂ) * xi 3 ((n.val : ℤ) * (2 - (l.val : ℤ))) := fun n ↦ by
      rw [hφ_sum n, mul_one, add_mul, add_mul, mul_assoc 2, mul_assoc (1 / 2 : ℂ)]
      have h0 : xi 3 (-((n.val : ℤ) * l.val)) = xi 3 ((n.val : ℤ) * (0 - (l.val : ℤ))) := by
        congr 1; ring
      have h1 : xi 3 ((n.val : ℤ) * 1) * xi 3 (-((n.val : ℤ) * l.val)) =
          xi 3 ((n.val : ℤ) * (1 - (l.val : ℤ))) := by rw [← xi_add_witness]; congr 1; ring
      have h2 : xi 3 ((n.val : ℤ) * 2) * xi 3 (-((n.val : ℤ) * l.val)) =
          xi 3 ((n.val : ℤ) * (2 - (l.val : ℤ))) := by rw [← xi_add_witness]; congr 1; ring
      rw [h1, h2, h0]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_xi_three_eq]
    fin_cases l <;> norm_num
  obtain ⟨hTφ, hGφ⟩ := isUnit_circulant_of_dftVec_ne_zero (by norm_num) φMod hdft_φ
  have hqPoly_eq : qPolyOfNodes u = 1 + Polynomial.X := by
    rw [qPolyOfNodes_def, Fin.prod_univ_one, hu0]; simp [sub_neg_eq_add]
  have hvecQ_0 : vecOfPoly 2 (qPolyOfNodes u) 0 = 1 := by
    rw [vecOfPoly_apply, hqPoly_eq, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X]; simp
  have hvecQ_1 : vecOfPoly 2 (qPolyOfNodes u) 1 = 1 := by
    rw [vecOfPoly_apply, hqPoly_eq, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X]; simp
  have hpars0 : parsevalInner q0 (vecOfPoly 2 (qPolyOfNodes u)) = 1 := by
    rw [parsevalInner_eq_dotProduct, Fin.sum_univ_two, hvecQ_0, hvecQ_1]
    simp [q0]
  have hq0_ne_dot : parsevalInner q0 (vecOfPoly 2 (qPolyOfNodes u)) ≠ 0 := by
    rw [hpars0]; norm_num
  have hα1 : α = 1 := by dsimp only [α]; rw [hpars0, inv_one]
  have hqStar_eq : qStar = vecOfPoly 2 (qPolyOfNodes u) := by
    dsimp only [qStar]; rw [hα1, one_smul]
  have hpStar_eq : pStar = vecOfPoly 1 (pPolyOfNodes 3 ΓMod u) := by
    dsimp only [pStar]; rw [hα1, one_smul]
  have hΓMod0 : ΓMod 0 = -2 := by
    dsimp only [ΓMod]; rw [hu0]; simp [Γ, M]
  have hpPoly_eq : pPolyOfNodes 3 ΓMod u = Polynomial.C (-4 / 3) := by
    rw [pPolyOfNodes_def, Fin.sum_univ_one, hΓMod0, hu0,
      show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ from by decide,
      Finset.prod_empty, mul_one]
    ext k
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> norm_num
  have hpStar0 : pStar 0 ≠ 0 := by
    rw [hpStar_eq, vecOfPoly_apply, hpPoly_eq]; norm_num
  have hsig : gMod = circConv φMod dTrue :=
    demodulated_signal_model_eq (Γ := Γ) M (by norm_num) hT hτN hband hM hden
  have hd0 : p1InitialEstimate φMod gMod = dTrue :=
    ((p1InitialEstimate_isLeastSquares φMod gMod hGφ).2.2.2 dTrue (by
      rw [(globalObjective_eq_zero_iff gMod φMod dTrue).mpr hsig.symm]
      exact globalObjective_nonneg gMod φMod _)).symm
  have hdegQ : (qPolyOfNodes u).natDegree < 2 :=
    Nat.lt_succ_of_le (natDegree_qPolyOfNodes_le u)
  have hdegP : (pPolyOfNodes 3 ΓMod u).natDegree < 1 := by
    have hp := natDegree_pPolyOfNodes_le (K := 1) 3 ΓMod u; omega
  have hpolyQ : polyOfVec qStar = qPolyOfNodes u := by
    rw [hqStar_eq, polyOfVec_vecOfPoly hdegQ]
  have hpolyP : polyOfVec pStar = pPolyOfNodes 3 ΓMod u := by
    rw [hpStar_eq, polyOfVec_vecOfPoly hdegP]
  have hqStar_ne : ∀ n : Fin 3, evalPolyVec qStar (xi 3 n.val) ≠ 0 := fun n h0 ↦ by
    rw [← eval_polyOfVec, hpolyQ, qPolyOfNodes_def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, _, hk⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hk
    exact hden k n hk
  have hdTrue_ratio : ∀ n : Fin 3,
      dTrue n = evalPolyVec pStar (xi 3 n.val) / evalPolyVec qStar (xi 3 n.val) := fun n ↦ by
    rw [← eval_polyOfVec pStar, ← eval_polyOfVec qStar, hpolyP, hpolyQ]
    exact rationalSpikeModel_eq_eval_div ΓMod u n fun k ↦ hden k n
  have hq0_nz : q0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [q0] at h0
  have hq0_qStar : parsevalInner q0 qStar = 1 := by rw [hqStar_eq, hpars0]
  have hUkkt : IsUnit (kktMatrix (p1MatC φMod (p1InitialEstimate φMod gMod) qStar)
      (Sum.elim q0 (0 : Fin 1 → ℂ))) :=
    kktMatrix_isUnit_of_one_spike_three φMod (p1InitialEstimate φMod gMod) qStar q0 pStar hTφ
      hqStar_ne (fun n ↦ by rw [hd0, hdTrue_ratio n]) hpStar0 hq0_nz hq0_qStar
  have hd_geom : ∀ n : Fin 3, dTrue n =
      -(2 / 3 : ℂ) * (1 - xi 3 ((n.val : ℤ) * 1) + xi 3 ((n.val : ℤ) * 2)) := fun n ↦ by
    dsimp only [dTrue]; rw [rationalSpikeModel_def, Fin.sum_univ_one, hΓMod0, hu0]
    have hdenom : 1 + xi 3 n.val ≠ 0 := by
      have h0 := hden 0 n
      rwa [hu0, neg_mul, sub_neg_eq_add, one_mul] at h0
    have hpow := xi_three_pow n
    have hx1 : xi 3 ((n.val : ℤ) * 1) = xi 3 n.val := by congr 1; ring
    have hx2 : xi 3 ((n.val : ℤ) * 2) = xi 3 n.val ^ 2 := by
      rw [show ((n.val : ℤ) * 2 : ℤ) = ((2 : ℕ) : ℤ) * (n.val : ℤ) by push_cast; ring,
        xi_mul_nat_witness]
    rw [hx1, hx2, show (-1 : ℂ) * xi 3 n.val = -xi 3 n.val by ring, sub_neg_eq_add,
      mul_div_assoc', div_eq_iff hdenom]
    linear_combination (2 / 3 : ℂ) * hpow
  have hdft_d : ∀ l : Fin 3, dftVec dTrue l ≠ 0 := fun l ↦ by
    rw [dftVec_apply]
    have hterm : ∀ n : Fin 3, dTrue n * xi 3 (-((n.val : ℤ) * l.val)) =
        -(2 / 3 : ℂ) * (xi 3 ((n.val : ℤ) * (0 - (l.val : ℤ))) -
          xi 3 ((n.val : ℤ) * (1 - (l.val : ℤ))) +
          xi 3 ((n.val : ℤ) * (2 - (l.val : ℤ)))) := fun n ↦ by
      rw [hd_geom n]
      have h0 : xi 3 (-((n.val : ℤ) * l.val)) = xi 3 ((n.val : ℤ) * (0 - (l.val : ℤ))) := by
        congr 1; ring
      have h1 : xi 3 ((n.val : ℤ) * 1) * xi 3 (-((n.val : ℤ) * l.val)) =
          xi 3 ((n.val : ℤ) * (1 - (l.val : ℤ))) := by rw [← xi_add_witness]; congr 1; ring
      have h2 : xi 3 ((n.val : ℤ) * 2) * xi 3 (-((n.val : ℤ) * l.val)) =
          xi 3 ((n.val : ℤ) * (2 - (l.val : ℤ))) := by rw [← xi_add_witness]; congr 1; ring
      linear_combination -(2 / 3 : ℂ) * (h0 - h1 + h2)
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_xi_three_eq]
    fin_cases l <;> norm_num
  have hGd : IsUnit (gramMatrix (Matrix.circulant dTrue)) :=
    (isUnit_circulant_of_dftVec_ne_zero (by norm_num) dTrue hdft_d).2
  obtain ⟨hkkt_fp, hτ_rec, hΓ_rec, hφ_rec⟩ :=
    blindToF_bandlimited_fixed_point_recovery (hτ := hτ) (by norm_num) (by norm_num) hT hτN M
      hIco hinj hband hM hgrid hden hGφ q0 hq0_ne_dot hUkkt hGd
  have hratio : evalRatioVec pStar qStar = dTrue := funext fun n ↦ by
    rw [evalRatioVec_def, hdTrue_ratio n]
  have hP2_true : p2LeastSquaresUpdate dTrue gMod = φMod :=
    ((p2LeastSquaresUpdate_isLeastSquares dTrue gMod hGd).2.2.2.2 φMod (by
      rw [(globalObjective_eq_zero_iff gMod φMod dTrue).mpr hsig.symm]
      exact globalObjective_nonneg gMod _ _)).symm
  obtain ⟨hterm, hstop, hres_phi, hres_d⟩ :=
    runBlindToFOp_fixed_point_stop gMod φMod dTrue q0 qStar pStar (le_refl (0 : ℝ))
      2 1 (le_refl 1) hkkt_fp hratio hP2_true hsig.symm
  have hmse0 : mse gMod (circConv (runBlindToFOp gMod q0 0 2 1
      { phi := φMod, d := dTrue, q := qStar, p := pStar, terminated := false }).phi
      (runBlindToFOp gMod q0 0 2 1
        { phi := φMod, d := dTrue, q := qStar, p := pStar, terminated := false }).d) = 0 := by
    rw [mse_eq_zero_iff (by norm_num), hres_phi, hres_d, hsig]
  refine ⟨hT, hτN, hsmooth, him_φ, hband, hM, hIco, hinj, hΓ_pos, hgrid, hden, hg_im, hinit0,
    hGφ, hq0_ne_dot, hUkkt, hGd, hsig, hkkt_fp, hτ_rec, hΓ_rec, hφ_rec, ?_,
    hterm, hstop, hmse0, hres_phi, hres_d⟩
  rw [hτ_rec]

end Papers.arxiv_2411_00893
