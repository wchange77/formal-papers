module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar Malangadan, Gaurav Raina, and Debayani
   Ghosh, "Synchronisation in TCP networks with Drop-Tail Queues", arXiv:2303.10220 (v1),
   https://arxiv.org/abs/2303.10220. Dedicated to the public domain (2023) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10220.Protocols

/-!
# Uncoupled TCP Fluid Linearizations, Harmonic Balance, and Intrinsic Frequencies

Formalization of the Section 3 uncoupled Drop-Tail fluid model linearizations, complex harmonic
balance derivations, general intrinsic oscillation frequency formulas, and protocol-specific
smooth-traffic intrinsic frequency tables (Tables 2 and 3) from Nizar Malangadan, Gaurav Raina,
and Debayani Ghosh, *Synchronisation in TCP networks with Drop-Tail Queues* (`arXiv:2303.10220v1`,
`template.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Exact Calculus Linearizations**:
  - `hasDerivAt_genTcpFluidRHS_of_isTcpEquilibrium`: general first-order directional derivative of
    the generalised TCP fluid equation at an equilibrium for an arbitrary differentiable packet
    loss function.
  - `genTcpLinearSmallRHS`, `hasDerivAt_edgeLossSmallBursty`,
    `hasDerivAt_genTcpFluidRHS_small_buffer`: small-buffer linearized fluid right-hand side and
    its exact derivation from the nonlinear fluid model.
  - `genTcpLinearInterRHS`, `hasDerivAt_edgeLossInterBursty`,
    `hasDerivAt_genTcpFluidRHS_inter_buffer`: intermediate-buffer linearized fluid right-hand side
    and its exact derivation in the active queue regime.
- **Complex Harmonic Balance**:
  - `harmonicAnsatz`, `hasDerivAt_harmonicAnsatz`: complex harmonic oscillation ansatz
    $r e^{\mathrm{i}(\omega t + \phi)}$ and its time derivative.
  - `hasDerivAt_harmonicAnsatz_small_iff`, `hasDerivAt_harmonicAnsatz_inter_iff`: exact
    equivalences between substituting the complex harmonic ansatz into the small- and
    intermediate-buffer linearized delay differential equations and the real/imaginary
    harmonic-balance equations.
- **Intrinsic Frequencies & Protocol Specializations**:
  - `intrinsicFreqSmall`, `intrinsicFreqSmall_of_harmonic_balance`,
    `intrinsicFreqSmall_of_harmonicAnsatz`: small-buffer intrinsic frequency and its harmonic
    balance derivation.
  - `unnumbered_small_imag_balance_eq_of_smooth`, `unnumbered_small_imag_balance_ne_of_bursty`:
    agreement for smooth traffic and discrepancy witness for bursty traffic concerning the omitted
    $1/n_m$ factor in the unnumbered small-buffer imaginary-part display.
  - `compoundIntrinsicFreqSmallSmooth`, `renoIntrinsicFreqSmallSmooth`,
    `illinoisIntrinsicFreqSmallSmooth`, `intrinsicFreqSmall_compound_smooth`,
    `intrinsicFreqSmall_reno_smooth`, `intrinsicFreqSmall_illinois_smooth`: Table 2 evaluations.
  - `intrinsicFreqInter`, `intrinsicFreqInter_of_harmonic_balance`,
    `intrinsicFreqInter_of_harmonicAnsatz`: intermediate-buffer intrinsic frequency and its
    harmonic balance derivation.
  - `compoundIntrinsicFreqInterSmooth`, `renoIntrinsicFreqInterSmooth`,
    `illinoisIntrinsicFreqInterSmooth`, `intrinsicFreqInter_compound_smooth`,
    `intrinsicFreqInter_illinois_smooth`, `intrinsicFreqInter_reno_smooth`: Table 3 evaluations.

## Source correspondence

- `eq:GenTCPLinearSmallBuffer` (Eq. (5)): `genTcpLinearSmallRHS`,
  `hasDerivAt_genTcpFluidRHS_small_buffer`.
- `eq:GenTCPthetaSmall` (Eq. (6)): `harmonicAnsatz`, `hasDerivAt_harmonicAnsatz`,
  `hasDerivAt_harmonicAnsatz_small_iff`, `unnumbered_small_imag_balance_eq_of_smooth`,
  `unnumbered_small_imag_balance_ne_of_bursty`.
- `eq:GenTCPFreqSmall` (Eq. (7)): `intrinsicFreqSmall`, `intrinsicFreqSmall_of_harmonic_balance`,
  `intrinsicFreqSmall_of_harmonicAnsatz`.
- `table:small_intrinsic_frequencies` (Table 2): `compoundIntrinsicFreqSmallSmooth`,
  `renoIntrinsicFreqSmallSmooth`, `illinoisIntrinsicFreqSmallSmooth`,
  `intrinsicFreqSmall_compound_smooth`, `intrinsicFreqSmall_reno_smooth`,
  `intrinsicFreqSmall_illinois_smooth`.
- `eq:GenTCPLinInter` (Eq. (11)): `genTcpLinearInterRHS`,
  `hasDerivAt_genTcpFluidRHS_inter_buffer`.
- `eq:thetaGeneralInter` (Eq. (12)): `hasDerivAt_harmonicAnsatz_inter_iff`.
- `eq:GenTCPFreqInter` (Eq. (13)): `intrinsicFreqInter`, `intrinsicFreqInter_of_harmonic_balance`,
  `intrinsicFreqInter_of_harmonicAnsatz`.
- `table:inter_intrinsic_frequencies` (Table 3): `compoundIntrinsicFreqInterSmooth`,
  `renoIntrinsicFreqInterSmooth`, `illinoisIntrinsicFreqInterSmooth`,
  `intrinsicFreqInter_compound_smooth`, `intrinsicFreqInter_illinois_smooth`,
  `intrinsicFreqInter_reno_smooth`.
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

/-! ### Exact Calculus Linearizations -/

private lemma hasDerivAt_comp_affine {f : ℝ → ℝ} {w_eq dw f' : ℝ}
    (hf : HasDerivAt f f' w_eq) :
    HasDerivAt (fun ε : ℝ ↦ f (w_eq + ε * dw)) (f' * dw) 0 := by
  have h_aff : HasDerivAt (fun ε : ℝ ↦ w_eq + ε * dw) dw 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dw).const_add w_eq
  have hf0 : HasDerivAt f f' (w_eq + 0 * dw) := by simpa using hf
  exact hf0.comp (0 : ℝ) h_aff

private lemma hasDerivAt_genTcpFluidRHS_trajectory {inc dec P : ℝ → ℝ}
    {τ w_eq dw_now dw_del dP : ℝ}
    (hinc : DifferentiableAt ℝ inc w_eq) (hdec : DifferentiableAt ℝ dec w_eq)
    (hP : HasDerivAt P dP 0)
    (hinc_ne : inc w_eq ≠ 0) (hdec_ne : dec w_eq ≠ 0) (hsum_ne : inc w_eq + dec w_eq ≠ 0)
    (heq : inc w_eq * (1 - P 0) = dec w_eq * P 0) :
    HasDerivAt
      (fun ε : ℝ ↦ genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (P ε))
      (-(inc w_eq / τ) * (tcpElasticityG inc dec w_eq * dw_now) -
        (w_eq / τ) * (inc w_eq + dec w_eq) * dP) 0 := by
  have hfun :
      (fun ε : ℝ ↦ genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (P ε)) =
        fun ε : ℝ ↦
          ((w_eq + ε * dw_del) / τ) *
            (inc (w_eq + ε * dw_now) * (1 - P ε) - dec (w_eq + ε * dw_now) * P ε) :=
    funext fun ε ↦ genTcpFluidRHS_def inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (P ε)
  rw [hfun]
  have h_inc := hasDerivAt_comp_affine hinc.hasDerivAt (dw := dw_now)
  have h_dec := hasDerivAt_comp_affine hdec.hasDerivAt (dw := dw_now)
  have h_q : HasDerivAt (fun ε : ℝ ↦ (w_eq + ε * dw_del) / τ) (dw_del / τ) 0 :=
    ((hasDerivAt_comp_affine (hasDerivAt_id w_eq) (dw := dw_del)).congr_deriv
      (one_mul _)).div_const τ
  have h_one_sub : HasDerivAt (fun ε : ℝ ↦ 1 - P ε) (-dP) 0 := hP.const_sub 1
  have h_prod := h_q.mul ((h_inc.mul h_one_sub).sub (h_dec.mul hP))
  refine h_prod.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, zero_mul, add_zero]
  have hzero : inc w_eq * (1 - P 0) - dec w_eq * P 0 = 0 := sub_eq_zero.mpr heq
  have hp0 : P 0 = inc w_eq / (inc w_eq + dec w_eq) :=
    eq_div_of_mul_eq hsum_ne (by linarith)
  have h1p0 : 1 - P 0 = dec w_eq / (inc w_eq + dec w_eq) :=
    eq_div_of_mul_eq hsum_ne (by linarith)
  rw [hzero, mul_zero, zero_add, h1p0, hp0, tcpElasticityG_def]
  field_simp
  ring

/-- General first-order directional derivative of the generalised TCP fluid equation at an
equilibrium point $\mathsf{w}_m^*$ for an arbitrary differentiable packet loss function $p$. -/
theorem hasDerivAt_genTcpFluidRHS_of_isTcpEquilibrium {inc dec p : ℝ → ℝ}
    {τ w_eq dw_now dw_del p' : ℝ}
    (hinc : DifferentiableAt ℝ inc w_eq) (hdec : DifferentiableAt ℝ dec w_eq)
    (hp : HasDerivAt p p' w_eq)
    (hinc_ne : inc w_eq ≠ 0) (hdec_ne : dec w_eq ≠ 0) (hsum_ne : inc w_eq + dec w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec p w_eq) :
    HasDerivAt
      (fun ε : ℝ ↦
        genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (p (w_eq + ε * dw_del)))
      (-(inc w_eq / τ) * (tcpElasticityG inc dec w_eq * dw_now) -
        (w_eq / τ) * (inc w_eq + dec w_eq) * p' * dw_del) 0 := by
  have heq0 :
      inc w_eq * (1 - p (w_eq + 0 * dw_del)) = dec w_eq * p (w_eq + 0 * dw_del) := by
    simpa only [zero_mul, add_zero] using (isTcpEquilibrium_iff inc dec p w_eq).mp heq
  have h_traj :=
    hasDerivAt_genTcpFluidRHS_trajectory (τ := τ) (dw_now := dw_now) (dw_del := dw_del)
      hinc hdec (hasDerivAt_comp_affine hp (dw := dw_del)) hinc_ne hdec_ne hsum_ne heq0
  exact h_traj.congr_deriv (by ring)

/-- Right-hand side of the linearized generalised TCP fluid equation for small Drop-Tail buffers:
$\Delta\dot{\mathsf{w}}_m(t) = -(i(\mathsf{w}_m^*)/\tau_m)\,
\bigl(g(\mathsf{w}_m^*)\Delta\mathsf{w}_m(t) + (b_m/n_m)\Delta\mathsf{w}_m(t-\tau_m)\bigr)$. -/
def genTcpLinearSmallRHS (inc dec : ℝ → ℝ) (τ b n w_eq dw_now dw_del : ℝ) : ℝ :=
  -(inc w_eq / τ) * (tcpElasticityG inc dec w_eq * dw_now + (b / n) * dw_del)

/-- Unfolding lemma for `genTcpLinearSmallRHS`. -/
theorem genTcpLinearSmallRHS_def (inc dec : ℝ → ℝ) (τ b n w_eq dw_now dw_del : ℝ) :
    genTcpLinearSmallRHS inc dec τ b n w_eq dw_now dw_del =
      -(inc w_eq / τ) * (tcpElasticityG inc dec w_eq * dw_now + (b / n) * dw_del) := by rfl

/-- Derivative of the small-buffer bursty packet loss function `edgeLossSmallBursty c' τ b n` at a
positive window size $\mathsf{w}_m^* > 0$. -/
theorem hasDerivAt_edgeLossSmallBursty {c' τ b n w_eq : ℝ}
    (hc : 0 < c') (hτ : 0 < τ) (hw : 0 < w_eq) :
    HasDerivAt (edgeLossSmallBursty c' τ b n)
      ((b / n) * edgeLossSmallBursty c' τ b n w_eq / w_eq) w_eq := by
  have hfun :
      edgeLossSmallBursty c' τ b n = fun w : ℝ ↦ (1 / n) * (w / (c' * τ)) ^ (b / n) :=
    funext (edgeLossSmallBursty_def c' τ b n)
  rw [hfun]
  have hct : 0 < c' * τ := mul_pos hc hτ
  have hratio : 0 < w_eq / (c' * τ) := div_pos hw hct
  have h_lin : HasDerivAt (fun w : ℝ ↦ w / (c' * τ)) (1 / (c' * τ)) w_eq := by
    simpa using (hasDerivAt_id w_eq).div_const (c' * τ)
  have h_mul := (h_lin.rpow_const (p := b / n) (Or.inl hratio.ne')).const_mul (1 / n)
  refine h_mul.congr_deriv ?_
  rw [Real.rpow_sub hratio (b / n) 1, Real.rpow_one]
  have hct_ne : c' * τ ≠ 0 := hct.ne'
  have hw_ne : w_eq ≠ 0 := hw.ne'
  field_simp

/-- Exact calculus linearization of the generalised TCP fluid model with small Drop-Tail buffers:
the first-order directional derivative of `genTcpFluidRHS` coupled with `edgeLossSmallBursty` at
equilibrium equals `genTcpLinearSmallRHS`. -/
theorem hasDerivAt_genTcpFluidRHS_small_buffer {inc dec : ℝ → ℝ}
    {c' τ b n w_eq dw_now dw_del : ℝ}
    (hc : 0 < c') (hτ : 0 < τ) (hw : 0 < w_eq)
    (hinc : DifferentiableAt ℝ inc w_eq) (hdec : DifferentiableAt ℝ dec w_eq)
    (hinc_ne : inc w_eq ≠ 0) (hdec_ne : dec w_eq ≠ 0) (hsum_ne : inc w_eq + dec w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec (edgeLossSmallBursty c' τ b n) w_eq) :
    HasDerivAt
      (fun ε : ℝ ↦
        genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del)
          (edgeLossSmallBursty c' τ b n (w_eq + ε * dw_del)))
      (genTcpLinearSmallRHS inc dec τ b n w_eq dw_now dw_del) 0 := by
  have hgen :=
    hasDerivAt_genTcpFluidRHS_of_isTcpEquilibrium (τ := τ) (dw_now := dw_now) (dw_del := dw_del)
      hinc hdec (hasDerivAt_edgeLossSmallBursty hc hτ hw) hinc_ne hdec_ne hsum_ne heq
  refine hgen.congr_deriv ?_
  rw [loss_eq_of_isTcpEquilibrium heq hsum_ne, genTcpLinearSmallRHS_def]
  have hw_ne : w_eq ≠ 0 := hw.ne'
  field_simp
  ring

/-- Right-hand side of the linearized generalised TCP fluid equation for intermediate Drop-Tail
buffers:
$\Delta\dot{\mathsf{w}}_m(t) = -(g(\mathsf{w}_m^*)i(\mathsf{w}_m^*)/\tau_m)\Delta\mathsf{w}_m(t) -
\bigl((i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))(c'_m)^{n_m}\tau_m^{n_m-1}/(\mathsf{w}_m^*)^{n_m}\bigr)
\Delta\mathsf{w}_m(t-\tau_m)$. -/
def genTcpLinearInterRHS (inc dec : ℝ → ℝ) (c' τ n w_eq dw_now dw_del : ℝ) : ℝ :=
  -(tcpElasticityG inc dec w_eq * inc w_eq / τ) * dw_now -
    ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * dw_del

/-- Unfolding lemma for `genTcpLinearInterRHS`. -/
theorem genTcpLinearInterRHS_def (inc dec : ℝ → ℝ) (c' τ n w_eq dw_now dw_del : ℝ) :
    genTcpLinearInterRHS inc dec c' τ n w_eq dw_now dw_del =
      -(tcpElasticityG inc dec w_eq * inc w_eq / τ) * dw_now -
        ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * dw_del := by rfl

/-- Derivative of the intermediate-buffer bursty packet loss function `edgeLossInterBursty c' τ n`
in the active congestion regime $\mathsf{w}_m^* > c'_m \tau_m > 0$ with $n_m > 0$. -/
theorem hasDerivAt_edgeLossInterBursty {c' τ n w_eq : ℝ}
    (hc : 0 < c') (hτ : 0 < τ) (hn : 0 < n) (hgt : c' * τ < w_eq) :
    HasDerivAt (edgeLossInterBursty c' τ n)
      (c' ^ n * τ ^ n / (w_eq * w_eq ^ n)) w_eq := by
  have hct : 0 < c' * τ := mul_pos hc hτ
  have hw : 0 < w_eq := lt_of_lt_of_le hct hgt.le
  have h_rpow : HasDerivAt (fun w : ℝ ↦ w ^ (-n)) (-n * w_eq ^ (-n - 1)) w_eq :=
    Real.hasDerivAt_rpow_const (Or.inl hw.ne')
  have h_smooth :
      HasDerivAt (fun w : ℝ ↦ (1 / n) * (1 - (c' * τ) ^ n * w ^ (-n)))
        ((1 / n) * (0 - (c' * τ) ^ n * (-n * w_eq ^ (-n - 1)))) w_eq :=
    ((hasDerivAt_const w_eq (1 : ℝ)).sub (h_rpow.const_mul ((c' * τ) ^ n))).const_mul (1 / n)
  have h_ev :
      (fun w : ℝ ↦ (1 / n) * (1 - (c' * τ) ^ n * w ^ (-n))) =ᶠ[nhds w_eq]
        edgeLossInterBursty c' τ n := by
    filter_upwards [Ioi_mem_nhds hgt] with w hw_mem
    have hw_pos : 0 < w := lt_trans hct hw_mem
    rw [edgeLossInterBursty_of_gt hc.le hτ.le hn hw_mem, Real.rpow_neg hw_pos.le, ← div_eq_mul_inv]
  refine (h_smooth.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  have hpow_neg : w_eq ^ (-n - 1) = 1 / (w_eq * w_eq ^ n) := by
    have h1 : -n - 1 = -(n + 1) := by ring
    rw [h1, Real.rpow_neg hw.le, Real.rpow_add_one hw.ne', mul_comm (w_eq ^ n) w_eq, one_div]
  rw [hpow_neg, Real.mul_rpow hc.le hτ.le]
  have hn_ne : n ≠ 0 := hn.ne'
  field_simp
  ring

/-- Exact calculus linearization of the generalised TCP fluid model with intermediate Drop-Tail
buffers: the first-order directional derivative of `genTcpFluidRHS` coupled with
`edgeLossInterBursty` at equilibrium in the active queue regime $\mathsf{w}_m^* > c'_m \tau_m$
equals `genTcpLinearInterRHS`. -/
theorem hasDerivAt_genTcpFluidRHS_inter_buffer {inc dec : ℝ → ℝ}
    {c' τ n w_eq dw_now dw_del : ℝ}
    (hc : 0 < c') (hτ : 0 < τ) (hn : 0 < n) (hgt : c' * τ < w_eq)
    (hinc : DifferentiableAt ℝ inc w_eq) (hdec : DifferentiableAt ℝ dec w_eq)
    (hinc_ne : inc w_eq ≠ 0) (hdec_ne : dec w_eq ≠ 0) (hsum_ne : inc w_eq + dec w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec (edgeLossInterBursty c' τ n) w_eq) :
    HasDerivAt
      (fun ε : ℝ ↦
        genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del)
          (edgeLossInterBursty c' τ n (w_eq + ε * dw_del)))
      (genTcpLinearInterRHS inc dec c' τ n w_eq dw_now dw_del) 0 := by
  have hgen :=
    hasDerivAt_genTcpFluidRHS_of_isTcpEquilibrium (τ := τ) (dw_now := dw_now) (dw_del := dw_del)
      hinc hdec (hasDerivAt_edgeLossInterBursty hc hτ hn hgt) hinc_ne hdec_ne hsum_ne heq
  refine hgen.congr_deriv ?_
  have hw_ne : w_eq ≠ 0 := (lt_trans (mul_pos hc hτ) hgt).ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [genTcpLinearInterRHS_def, Real.rpow_sub_one hτ_ne n]
  field_simp

/-! ### Complex Harmonic Balance Derivations -/

/-- Complex harmonic oscillation ansatz
$\Delta \mathsf{w}_m(t) = r e^{\mathrm{i}(\omega t + \phi)}$ with real amplitude $r$, angular
frequency $\omega$, and phase $\phi$. -/
def harmonicAnsatz (r ω ϕ t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * ((ω * t + ϕ : ℝ) : ℂ))

/-- Unfolding lemma for `harmonicAnsatz`. -/
theorem harmonicAnsatz_def (r ω ϕ t : ℝ) :
    harmonicAnsatz r ω ϕ t = (r : ℂ) * Complex.exp (Complex.I * ((ω * t + ϕ : ℝ) : ℂ)) := by rfl

/-- Exact time derivative of the complex harmonic oscillation ansatz:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(r e^{\mathrm{i}(\omega t + \phi)}\bigr) =
\mathrm{i}\omega r e^{\mathrm{i}(\omega t + \phi)}$. -/
theorem hasDerivAt_harmonicAnsatz (r ω ϕ t : ℝ) :
    HasDerivAt (harmonicAnsatz r ω ϕ) (Complex.I * (ω : ℂ) * harmonicAnsatz r ω ϕ t) t := by
  have hfun :
      harmonicAnsatz r ω ϕ =
        fun x : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * ((ω * x + ϕ : ℝ) : ℂ)) :=
    funext (harmonicAnsatz_def r ω ϕ)
  rw [hfun]
  have hθ : HasDerivAt (fun x : ℝ ↦ ω * x + ϕ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const ϕ
  have hθC : HasDerivAt (fun x : ℝ ↦ ((ω * x + ϕ : ℝ) : ℂ)) (ω : ℂ) t :=
    hθ.ofReal_comp
  have hIθ : HasDerivAt (fun x : ℝ ↦ Complex.I * ((ω * x + ϕ : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t :=
    hθC.const_mul Complex.I
  have hexp := (hIθ.cexp).const_mul (r : ℂ)
  refine hexp.congr_deriv ?_
  ring

private lemma harmonicAnsatz_ne_zero {r : ℝ} (hr : r ≠ 0) (ω ϕ t : ℝ) :
    harmonicAnsatz r ω ϕ t ≠ 0 := by
  rw [harmonicAnsatz_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

private lemma harmonicAnsatz_sub_delay (r ω ϕ τ t : ℝ) :
    harmonicAnsatz r ω ϕ (t - τ) =
      ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) *
        harmonicAnsatz r ω ϕ t := by
  rw [harmonicAnsatz_def, harmonicAnsatz_def]
  have hexp_arg :
      Complex.I * ((ω * (t - τ) + ϕ : ℝ) : ℂ) =
        (-(ω * τ : ℝ) : ℂ) * Complex.I + Complex.I * ((ω * t + ϕ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp_arg, Complex.exp_add]
  have heuler :
      Complex.exp ((-(ω * τ : ℝ) : ℂ) * Complex.I) =
        (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have hneg : (-(ω * τ : ℝ) : ℂ) = ((-(ω * τ) : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [heuler]
  ring

private lemma hasDerivAt_harmonicAnsatz_linear_delay_iff {r ω ϕ τ a b_coeff t : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (harmonicAnsatz r ω ϕ)
      ((-(a : ℂ)) * harmonicAnsatz r ω ϕ t - (b_coeff : ℂ) * harmonicAnsatz r ω ϕ (t - τ)) t ↔
      a + b_coeff * Real.cos (ω * τ) = 0 ∧ ω - b_coeff * Real.sin (ω * τ) = 0 := by
  have hderiv := hasDerivAt_harmonicAnsatz r ω ϕ t
  have hne : harmonicAnsatz r ω ϕ t ≠ 0 := harmonicAnsatz_ne_zero hr ω ϕ t
  constructor
  · intro hode
    have heq :
        (-(a : ℂ)) * harmonicAnsatz r ω ϕ t - (b_coeff : ℂ) * harmonicAnsatz r ω ϕ (t - τ) =
          Complex.I * (ω : ℂ) * harmonicAnsatz r ω ϕ t :=
      hode.unique hderiv
    rw [harmonicAnsatz_sub_delay] at heq
    have hfactor :
        ((-(a : ℂ)) - (b_coeff : ℂ) *
            ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I)) *
          harmonicAnsatz r ω ϕ t = (Complex.I * (ω : ℂ)) * harmonicAnsatz r ω ϕ t := by
      calc
        ((-(a : ℂ)) - (b_coeff : ℂ) *
              ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I)) *
            harmonicAnsatz r ω ϕ t
          = (-(a : ℂ)) * harmonicAnsatz r ω ϕ t -
              (b_coeff : ℂ) *
                (((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) *
                  harmonicAnsatz r ω ϕ t) := by ring
        _ = (Complex.I * (ω : ℂ)) * harmonicAnsatz r ω ϕ t := heq
    have hcancel := mul_right_cancel₀ hne hfactor
    have hre := congrArg Complex.re hcancel
    have him := congrArg Complex.im hcancel
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im,
      Complex.mul_im, zero_mul, mul_zero, sub_zero, zero_sub, mul_one, one_mul,
      add_zero] at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hreal, himag⟩
    refine hderiv.congr_deriv ?_
    rw [harmonicAnsatz_sub_delay]
    have hcoeff :
        Complex.I * (ω : ℂ) =
          -(a : ℂ) - (b_coeff : ℂ) *
            ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.sub_im,
          zero_mul, mul_zero, sub_zero, zero_sub, mul_one, add_zero]
        linarith
      · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          Complex.ofReal_re, Complex.sub_im, Complex.neg_im, Complex.mul_re, Complex.sub_re,
          zero_mul, mul_zero, sub_zero, zero_sub, mul_one, one_mul, add_zero, neg_zero]
        linarith
    rw [hcoeff]
    ring

/-- Complex harmonic-balance equivalence for the linearized small-buffer generalised TCP fluid
model: for nonzero amplitude $r$, nonzero increase rate $i(\mathsf{w}_m^*)$, and nonzero round-trip
time $\tau_m$, the harmonic ansatz $r e^{\mathrm{i}(\omega_m t + \phi_m)}$ solves the linearized
small-buffer delay differential equation at time $t$ if and only if the real and imaginary
harmonic-balance relations hold. -/
theorem hasDerivAt_harmonicAnsatz_small_iff {inc dec : ℝ → ℝ} {r ω ϕ τ b n w_eq t : ℝ}
    (hr : r ≠ 0) (hinc : inc w_eq ≠ 0) (hτ : τ ≠ 0) :
    HasDerivAt (harmonicAnsatz r ω ϕ)
      ((-(inc w_eq / τ : ℝ) : ℂ) *
        ((tcpElasticityG inc dec w_eq : ℂ) * harmonicAnsatz r ω ϕ t +
          ((b / n : ℝ) : ℂ) * harmonicAnsatz r ω ϕ (t - τ))) t ↔
      tcpElasticityG inc dec w_eq + (b / n) * Real.cos (ω * τ) = 0 ∧
        ω - (inc w_eq / τ) * (b / n) * Real.sin (ω * τ) = 0 := by
  have hrhs :
      ((-(inc w_eq / τ : ℝ) : ℂ) *
        ((tcpElasticityG inc dec w_eq : ℂ) * harmonicAnsatz r ω ϕ t +
          ((b / n : ℝ) : ℂ) * harmonicAnsatz r ω ϕ (t - τ))) =
        (-(((inc w_eq / τ) * tcpElasticityG inc dec w_eq : ℝ) : ℂ)) * harmonicAnsatz r ω ϕ t -
          (((inc w_eq / τ) * (b / n) : ℝ) : ℂ) * harmonicAnsatz r ω ϕ (t - τ) := by
    push_cast
    ring
  rw [hrhs, hasDerivAt_harmonicAnsatz_linear_delay_iff hr]
  have hrate : inc w_eq / τ ≠ 0 := div_ne_zero hinc hτ
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, him⟩
    have hmul :
        (inc w_eq / τ) * (tcpElasticityG inc dec w_eq + (b / n) * Real.cos (ω * τ)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hrate
  · rintro ⟨hre, him⟩
    refine ⟨?_, him⟩
    calc
      inc w_eq / τ * tcpElasticityG inc dec w_eq + inc w_eq / τ * (b / n) * Real.cos (ω * τ)
        = (inc w_eq / τ) * (tcpElasticityG inc dec w_eq + (b / n) * Real.cos (ω * τ)) := by ring
      _ = 0 := by rw [hre, mul_zero]

/-- Complex harmonic-balance equivalence for the linearized intermediate-buffer generalised TCP
fluid model: for nonzero amplitude $r$, the harmonic ansatz $r e^{\mathrm{i}(\omega_m t + \phi_m)}$
solves the linearized intermediate-buffer delay differential equation at time $t$ if and only if
the real and imaginary harmonic-balance relations hold. -/
theorem hasDerivAt_harmonicAnsatz_inter_iff {inc dec : ℝ → ℝ} {r ω ϕ c' τ n w_eq t : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (harmonicAnsatz r ω ϕ)
      ((-(tcpElasticityG inc dec w_eq * inc w_eq / τ : ℝ) : ℂ) * harmonicAnsatz r ω ϕ t -
        (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n : ℝ) : ℂ) *
          harmonicAnsatz r ω ϕ (t - τ)) t ↔
      tcpElasticityG inc dec w_eq * inc w_eq / τ +
        ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * Real.cos (ω * τ) = 0 ∧
      ω - ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * Real.sin (ω * τ) = 0 := by
  have hrhs :
      ((-(tcpElasticityG inc dec w_eq * inc w_eq / τ : ℝ) : ℂ) * harmonicAnsatz r ω ϕ t -
        (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n : ℝ) : ℂ) *
          harmonicAnsatz r ω ϕ (t - τ)) =
        (-((tcpElasticityG inc dec w_eq * inc w_eq / τ : ℝ) : ℂ)) * harmonicAnsatz r ω ϕ t -
          (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n : ℝ) : ℂ) *
            harmonicAnsatz r ω ϕ (t - τ) := by
    push_cast
    ring
  rw [hrhs]
  exact hasDerivAt_harmonicAnsatz_linear_delay_iff hr

/-! ### Small-Buffer Intrinsic Frequency and Smooth-Traffic Specializations -/

/-- Intrinsic oscillation frequency of the generalised TCP fluid model with small Drop-Tail buffers:
$\omega_m = (i(\mathsf{w}_m^*)/\tau_m)\,\sqrt{(b_m/n_m)^2 - g(\mathsf{w}_m^*)^2}$. -/
def intrinsicFreqSmall (inc dec : ℝ → ℝ) (τ b n w_eq : ℝ) : ℝ :=
  (inc w_eq / τ) * Real.sqrt ((b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2)

/-- Unfolding lemma for `intrinsicFreqSmall`. -/
theorem intrinsicFreqSmall_def (inc dec : ℝ → ℝ) (τ b n w_eq : ℝ) :
    intrinsicFreqSmall inc dec τ b n w_eq =
      (inc w_eq / τ) * Real.sqrt ((b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2) := by rfl

/-- Harmonic-balance derivation of the small-buffer intrinsic frequency: eliminating
$\omega_m \tau_m$ between the real and imaginary harmonic-balance relations yields
`intrinsicFreqSmall`. -/
theorem intrinsicFreqSmall_of_harmonic_balance {inc dec : ℝ → ℝ} {τ b n w_eq ω : ℝ}
    (hreal : tcpElasticityG inc dec w_eq + (b / n) * Real.cos (ω * τ) = 0)
    (himag : ω - (inc w_eq / τ) * (b / n) * Real.sin (ω * τ) = 0)
    (hsin : 0 ≤ (b / n) * Real.sin (ω * τ)) :
    ω = intrinsicFreqSmall inc dec τ b n w_eq := by
  have hcos : (b / n) * Real.cos (ω * τ) = -tcpElasticityG inc dec w_eq :=
    eq_neg_of_add_eq_zero_right hreal
  have hsq :
      ((b / n) * Real.sin (ω * τ)) ^ 2 = (b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2 := by
    calc
      ((b / n) * Real.sin (ω * τ)) ^ 2
        = (b / n) ^ 2 * (Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2) -
            ((b / n) * Real.cos (ω * τ)) ^ 2 := by ring
      _ = (b / n) ^ 2 * 1 - (-tcpElasticityG inc dec w_eq) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, hcos]
      _ = (b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2 := by ring
  have hsqrt :
      (b / n) * Real.sin (ω * τ) =
        Real.sqrt ((b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2) := by
    rw [← hsq, Real.sqrt_sq hsin]
  rw [intrinsicFreqSmall_def, ← hsqrt]
  linarith

/-- End-to-end derivation of the small-buffer intrinsic frequency directly from the complex
harmonic ansatz solving the linearized small-buffer fluid delay differential equation. -/
theorem intrinsicFreqSmall_of_harmonicAnsatz {inc dec : ℝ → ℝ}
    {r ω ϕ τ b n w_eq t : ℝ} (hr : r ≠ 0) (hinc : inc w_eq ≠ 0) (hτ : τ ≠ 0)
    (hode :
      HasDerivAt (harmonicAnsatz r ω ϕ)
        ((-(inc w_eq / τ : ℝ) : ℂ) *
          ((tcpElasticityG inc dec w_eq : ℂ) * harmonicAnsatz r ω ϕ t +
            ((b / n : ℝ) : ℂ) * harmonicAnsatz r ω ϕ (t - τ))) t)
    (hsin : 0 ≤ (b / n) * Real.sin (ω * τ)) :
    ω = intrinsicFreqSmall inc dec τ b n w_eq := by
  obtain ⟨hreal, himag⟩ := (hasDerivAt_harmonicAnsatz_small_iff hr hinc hτ).mp hode
  exact intrinsicFreqSmall_of_harmonic_balance hreal himag hsin

/-- For smooth traffic ($n_m = 1$), the imaginary-part expression omitting the $1/n_m$ factor
coincides with the exact small-buffer imaginary harmonic-balance expression. -/
theorem unnumbered_small_imag_balance_eq_of_smooth (inc : ℝ → ℝ) (τ b w_eq ω : ℝ) :
    ω - (inc w_eq / τ) * b * Real.sin (ω * τ) =
      ω - (inc w_eq / τ) * (b / 1) * Real.sin (ω * τ) := by
  rw [div_one]

/-- Discrepancy witness for bursty traffic ($n_m \notin \{0, 1\}$): when all remaining factors are
nonzero, the imaginary-part expression
$\omega_m - (i(\mathsf{w}_m^*)/\tau_m)\,b_m \sin(\omega_m \tau_m)$ omitting $1/n_m$ differs from
the exact small-buffer imaginary harmonic-balance expression
$\omega_m - (i(\mathsf{w}_m^*)/\tau_m)\,(b_m/n_m)\sin(\omega_m \tau_m)$. -/
theorem unnumbered_small_imag_balance_ne_of_bursty {inc : ℝ → ℝ} {τ b n w_eq ω : ℝ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hinc : inc w_eq ≠ 0) (hτ : τ ≠ 0) (hb : b ≠ 0)
    (hsin : Real.sin (ω * τ) ≠ 0) :
    ω - (inc w_eq / τ) * b * Real.sin (ω * τ) ≠
      ω - (inc w_eq / τ) * (b / n) * Real.sin (ω * τ) := by
  intro h
  have hdiff : (inc w_eq / τ) * b * Real.sin (ω * τ) * (1 - 1 / n) = 0 := by
    calc
      (inc w_eq / τ) * b * Real.sin (ω * τ) * (1 - 1 / n)
        = (ω - (inc w_eq / τ) * (b / n) * Real.sin (ω * τ)) -
            (ω - (inc w_eq / τ) * b * Real.sin (ω * τ)) := by ring
      _ = 0 := by rw [h, sub_self]
  have hprod_ne : (inc w_eq / τ) * b * Real.sin (ω * τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hinc hτ) hb) hsin
  have hone_div : 1 / n = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hprod_ne)).symm
  exact hn1 ((div_eq_one_iff_eq hn0).mp hone_div).symm

/-- Small-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for Compound TCP:
$\omega_m = (\alpha (\mathsf{w}_m^*)^{k-1}/\tau_m)\,
\sqrt{b_m^2 - (k - 2)^2(1 - p_m(\mathsf{w}_m^*))^2}$. -/
def compoundIntrinsicFreqSmallSmooth (α k τ b w_eq p_eq : ℝ) : ℝ :=
  (α * w_eq ^ (k - 1) / τ) * Real.sqrt (b ^ 2 - (k - 2) ^ 2 * (1 - p_eq) ^ 2)

/-- Unfolding lemma for `compoundIntrinsicFreqSmallSmooth`. -/
theorem compoundIntrinsicFreqSmallSmooth_def (α k τ b w_eq p_eq : ℝ) :
    compoundIntrinsicFreqSmallSmooth α k τ b w_eq p_eq =
      (α * w_eq ^ (k - 1) / τ) * Real.sqrt (b ^ 2 - (k - 2) ^ 2 * (1 - p_eq) ^ 2) := by rfl

/-- Small-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for TCP Reno:
$\omega_m = (1/(\mathsf{w}_m^* \tau_m))\,\sqrt{b_m^2 - 4(1 - p_m(\mathsf{w}_m^*))^2}$. -/
def renoIntrinsicFreqSmallSmooth (τ b w_eq p_eq : ℝ) : ℝ :=
  (1 / (w_eq * τ)) * Real.sqrt (b ^ 2 - 4 * (1 - p_eq) ^ 2)

/-- Unfolding lemma for `renoIntrinsicFreqSmallSmooth`. -/
theorem renoIntrinsicFreqSmallSmooth_def (τ b w_eq p_eq : ℝ) :
    renoIntrinsicFreqSmallSmooth τ b w_eq p_eq =
      (1 / (w_eq * τ)) * Real.sqrt (b ^ 2 - 4 * (1 - p_eq) ^ 2) := by rfl

/-- Small-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for TCP Illinois:
$\omega_m = (\alpha_{\max}/(\mathsf{w}_m^* \tau_m))\,
\sqrt{b_m^2 - 4(1 - p_m(\mathsf{w}_m^*))^2}$. -/
def illinoisIntrinsicFreqSmallSmooth (α_max τ b w_eq p_eq : ℝ) : ℝ :=
  (α_max / (w_eq * τ)) * Real.sqrt (b ^ 2 - 4 * (1 - p_eq) ^ 2)

/-- Unfolding lemma for `illinoisIntrinsicFreqSmallSmooth`. -/
theorem illinoisIntrinsicFreqSmallSmooth_def (α_max τ b w_eq p_eq : ℝ) :
    illinoisIntrinsicFreqSmallSmooth α_max τ b w_eq p_eq =
      (α_max / (w_eq * τ)) * Real.sqrt (b ^ 2 - 4 * (1 - p_eq) ^ 2) := by rfl

/-- At equilibrium with $n_m = 1$, the general small-buffer intrinsic frequency `intrinsicFreqSmall`
for Compound TCP evaluates to `compoundIntrinsicFreqSmallSmooth`. -/
theorem intrinsicFreqSmall_compound_smooth {α β k τ b w_eq : ℝ} {p : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w_eq)
    (heq : IsTcpEquilibrium (compoundWindowInc α k) (compoundWindowDec β) p w_eq) :
    intrinsicFreqSmall (compoundWindowInc α k) (compoundWindowDec β) τ b 1 w_eq =
      compoundIntrinsicFreqSmallSmooth α k τ b w_eq (p w_eq) := by
  rw [intrinsicFreqSmall_def, compoundIntrinsicFreqSmallSmooth_def,
    tcpElasticityG_compound_of_isTcpEquilibrium hα hβ hw heq, compoundWindowInc_def, div_one]
  congr 2; ring

/-- At equilibrium with $n_m = 1$, the general small-buffer intrinsic frequency `intrinsicFreqSmall`
for TCP Reno evaluates to `renoIntrinsicFreqSmallSmooth`. -/
theorem intrinsicFreqSmall_reno_smooth {τ b w_eq : ℝ} {p : ℝ → ℝ}
    (hw : 0 < w_eq) (heq : IsTcpEquilibrium renoWindowInc renoWindowDec p w_eq) :
    intrinsicFreqSmall renoWindowInc renoWindowDec τ b 1 w_eq =
      renoIntrinsicFreqSmallSmooth τ b w_eq (p w_eq) := by
  rw [intrinsicFreqSmall_def, renoIntrinsicFreqSmallSmooth_def,
    tcpElasticityG_reno_of_isTcpEquilibrium hw heq, renoWindowInc_def, div_one, div_div]
  congr 2; ring

/-- At equilibrium with $n_m = 1$, the general small-buffer intrinsic frequency `intrinsicFreqSmall`
for TCP Illinois evaluates to `illinoisIntrinsicFreqSmallSmooth`. -/
theorem intrinsicFreqSmall_illinois_smooth {α_max β_min τ b w_eq : ℝ} {p : ℝ → ℝ}
    (hα : 0 < α_max) (hβ : 0 < β_min) (hw : 0 < w_eq)
    (heq : IsTcpEquilibrium (illinoisWindowInc α_max) (illinoisWindowDec β_min) p w_eq) :
    intrinsicFreqSmall (illinoisWindowInc α_max) (illinoisWindowDec β_min) τ b 1 w_eq =
      illinoisIntrinsicFreqSmallSmooth α_max τ b w_eq (p w_eq) := by
  rw [intrinsicFreqSmall_def, illinoisIntrinsicFreqSmallSmooth_def,
    tcpElasticityG_illinois_of_isTcpEquilibrium hα hβ hw heq, illinoisWindowInc_def, div_one,
    div_div]
  congr 2; ring

/-! ### Intermediate-Buffer Intrinsic Frequency and Smooth-Traffic Specializations -/

/-- Intrinsic oscillation frequency of the generalised TCP fluid model with intermediate Drop-Tail
buffers:
$\omega_m = \sqrt{\bigl((i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))(c'_m)^{n_m}\tau_m^{n_m-1} /
(\mathsf{w}_m^*)^{n_m}\bigr)^2 - \bigl(i(\mathsf{w}_m^*)g(\mathsf{w}_m^*)/\tau_m\bigr)^2}$. -/
def intrinsicFreqInter (inc dec : ℝ → ℝ) (c' τ n w_eq : ℝ) : ℝ :=
  Real.sqrt
    (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) ^ 2 -
      (inc w_eq * tcpElasticityG inc dec w_eq / τ) ^ 2)

/-- Unfolding lemma for `intrinsicFreqInter`. -/
theorem intrinsicFreqInter_def (inc dec : ℝ → ℝ) (c' τ n w_eq : ℝ) :
    intrinsicFreqInter inc dec c' τ n w_eq =
      Real.sqrt
        (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) ^ 2 -
          (inc w_eq * tcpElasticityG inc dec w_eq / τ) ^ 2) := by rfl

/-- Harmonic-balance derivation of the intermediate-buffer intrinsic frequency: eliminating
$\omega_m \tau_m$ between the real and imaginary harmonic-balance equations yields
`intrinsicFreqInter`. -/
theorem intrinsicFreqInter_of_harmonic_balance {inc dec : ℝ → ℝ} {c' τ n w_eq ω : ℝ}
    (hreal :
      tcpElasticityG inc dec w_eq * inc w_eq / τ +
        ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * Real.cos (ω * τ) = 0)
    (himag :
      ω - ((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n) * Real.sin (ω * τ) = 0)
    (hω : 0 ≤ ω) :
    ω = intrinsicFreqInter inc dec c' τ n w_eq := by
  set A := (inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n
  have hcos : A * Real.cos (ω * τ) = -(tcpElasticityG inc dec w_eq * inc w_eq / τ) :=
    eq_neg_of_add_eq_zero_right hreal
  have hsin : ω = A * Real.sin (ω * τ) := sub_eq_zero.mp himag
  have hsq : ω ^ 2 = A ^ 2 - (inc w_eq * tcpElasticityG inc dec w_eq / τ) ^ 2 := by
    calc
      ω ^ 2 = (A * Real.sin (ω * τ)) ^ 2 := congrArg (· ^ 2) hsin
      _ = A ^ 2 * (Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2) - (A * Real.cos (ω * τ)) ^ 2 := by
        ring
      _ = A ^ 2 * 1 - (-(tcpElasticityG inc dec w_eq * inc w_eq / τ)) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, hcos]
      _ = A ^ 2 - (inc w_eq * tcpElasticityG inc dec w_eq / τ) ^ 2 := by ring
  rw [intrinsicFreqInter_def, ← hsq, Real.sqrt_sq hω]

/-- End-to-end derivation of the intermediate-buffer intrinsic frequency directly from the complex
harmonic ansatz solving the linearized intermediate-buffer fluid delay differential equation. -/
theorem intrinsicFreqInter_of_harmonicAnsatz {inc dec : ℝ → ℝ}
    {r ω ϕ c' τ n w_eq t : ℝ} (hr : r ≠ 0)
    (hode :
      HasDerivAt (harmonicAnsatz r ω ϕ)
        ((-(tcpElasticityG inc dec w_eq * inc w_eq / τ : ℝ) : ℂ) * harmonicAnsatz r ω ϕ t -
          (((inc w_eq + dec w_eq) * c' ^ n * τ ^ (n - 1) / w_eq ^ n : ℝ) : ℂ) *
            harmonicAnsatz r ω ϕ (t - τ)) t)
    (hω : 0 ≤ ω) :
    ω = intrinsicFreqInter inc dec c' τ n w_eq := by
  obtain ⟨hreal, himag⟩ := (hasDerivAt_harmonicAnsatz_inter_iff hr).mp hode
  exact intrinsicFreqInter_of_harmonic_balance hreal himag hω

/-- Intermediate-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for Compound TCP:
$\omega_m = (\beta \mathsf{w}_m^* / \tau_m)\,\sqrt{1 - (k - 2)^2 p_m(\mathsf{w}_m^*)^2}$. -/
def compoundIntrinsicFreqInterSmooth (β k τ w_eq p_eq : ℝ) : ℝ :=
  (β * w_eq / τ) * Real.sqrt (1 - (k - 2) ^ 2 * p_eq ^ 2)

/-- Unfolding lemma for `compoundIntrinsicFreqInterSmooth`. -/
theorem compoundIntrinsicFreqInterSmooth_def (β k τ w_eq p_eq : ℝ) :
    compoundIntrinsicFreqInterSmooth β k τ w_eq p_eq =
      (β * w_eq / τ) * Real.sqrt (1 - (k - 2) ^ 2 * p_eq ^ 2) := by rfl

/-- Intermediate-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for TCP Reno:
$\omega_m = (\mathsf{w}_m^* / (2\tau_m))\,\sqrt{1 - 4 p_m(\mathsf{w}_m^*)^2}$. -/
def renoIntrinsicFreqInterSmooth (τ w_eq p_eq : ℝ) : ℝ :=
  (w_eq / (2 * τ)) * Real.sqrt (1 - 4 * p_eq ^ 2)

/-- Unfolding lemma for `renoIntrinsicFreqInterSmooth`. -/
theorem renoIntrinsicFreqInterSmooth_def (τ w_eq p_eq : ℝ) :
    renoIntrinsicFreqInterSmooth τ w_eq p_eq =
      (w_eq / (2 * τ)) * Real.sqrt (1 - 4 * p_eq ^ 2) := by rfl

/-- Intermediate-buffer smooth-traffic ($n_m = 1$) intrinsic frequency for TCP Illinois:
$\omega_m = (\beta_{\min} \mathsf{w}_m^* / \tau_m)\,\sqrt{1 - 4 p_m(\mathsf{w}_m^*)^2}$. -/
def illinoisIntrinsicFreqInterSmooth (β_min τ w_eq p_eq : ℝ) : ℝ :=
  (β_min * w_eq / τ) * Real.sqrt (1 - 4 * p_eq ^ 2)

/-- Unfolding lemma for `illinoisIntrinsicFreqInterSmooth`. -/
theorem illinoisIntrinsicFreqInterSmooth_def (β_min τ w_eq p_eq : ℝ) :
    illinoisIntrinsicFreqInterSmooth β_min τ w_eq p_eq =
      (β_min * w_eq / τ) * Real.sqrt (1 - 4 * p_eq ^ 2) := by rfl

private lemma inter_smooth_first_term_eq_dec_div_rtt {inc dec : ℝ → ℝ} {c' τ w_eq : ℝ}
    (hc : 0 ≤ c') (hτ : 0 < τ) (hw : c' * τ < w_eq) (hsum : inc w_eq + dec w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec (edgeLossInterSmooth c' τ) w_eq) :
    (inc w_eq + dec w_eq) * c' ^ (1 : ℝ) * τ ^ ((1 : ℝ) - 1) / w_eq ^ (1 : ℝ) =
      dec w_eq / τ := by
  rw [sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_one, mul_one]
  have hp : edgeLossInterSmooth c' τ w_eq = 1 - c' * τ / w_eq :=
    edgeLossInterSmooth_of_gt hc hτ.le hw
  have h1p : 1 - edgeLossInterSmooth c' τ w_eq = c' * τ / w_eq := by linarith
  have hdec : dec w_eq / (inc w_eq + dec w_eq) = c' * τ / w_eq := by
    rw [← one_sub_loss_eq_of_isTcpEquilibrium heq hsum, h1p]
  have hmul : (inc w_eq + dec w_eq) * (c' * τ / w_eq) = dec w_eq := by
    rw [← hdec, mul_div_cancel₀ _ hsum]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  calc
    (inc w_eq + dec w_eq) * c' / w_eq = ((inc w_eq + dec w_eq) * (c' * τ / w_eq)) / τ := by
      field_simp
    _ = dec w_eq / τ := by rw [hmul]

/-- At smooth intermediate-buffer equilibrium ($n_m = 1$, $\mathsf{w}_m^* > c'_m \tau_m$), the
general intermediate-buffer intrinsic frequency `intrinsicFreqInter` for Compound TCP evaluates to
`compoundIntrinsicFreqInterSmooth`. -/
theorem intrinsicFreqInter_compound_smooth {α β k c' τ w_eq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c') (hτ : 0 < τ) (hw : c' * τ < w_eq)
    (heq :
      IsTcpEquilibrium (compoundWindowInc α k) (compoundWindowDec β)
        (edgeLossInterSmooth c' τ) w_eq) :
    intrinsicFreqInter (compoundWindowInc α k) (compoundWindowDec β) c' τ 1 w_eq =
      compoundIntrinsicFreqInterSmooth β k τ w_eq (edgeLossInterSmooth c' τ w_eq) := by
  have hw_pos : 0 < w_eq := lt_of_le_of_lt (mul_nonneg hc hτ.le) hw
  have hinc_pos : 0 < compoundWindowInc α k w_eq := by
    rw [compoundWindowInc_def]
    exact mul_pos hα (Real.rpow_pos_of_pos hw_pos (k - 1))
  have hdec_pos : 0 < compoundWindowDec β w_eq := by
    rw [compoundWindowDec_def]
    exact mul_pos hβ hw_pos
  have hsum_ne : compoundWindowInc α k w_eq + compoundWindowDec β w_eq ≠ 0 :=
    (add_pos hinc_pos hdec_pos).ne'
  rw [intrinsicFreqInter_def, compoundIntrinsicFreqInterSmooth_def,
    inter_smooth_first_term_eq_dec_div_rtt hc hτ hw hsum_ne heq,
    tcpElasticityG_compound hα.ne' hβ.ne' hw_pos]
  have hsecond :
      compoundWindowInc α k w_eq *
          ((2 - k) * (compoundWindowDec β w_eq /
            (compoundWindowInc α k w_eq + compoundWindowDec β w_eq))) / τ =
        (compoundWindowDec β w_eq / τ) * ((2 - k) * edgeLossInterSmooth c' τ w_eq) := by
    rw [loss_eq_of_isTcpEquilibrium heq hsum_ne]; ring
  rw [hsecond, compoundWindowDec_def]
  have hfactor :
      (β * w_eq / τ) ^ 2 - (β * w_eq / τ * ((2 - k) * edgeLossInterSmooth c' τ w_eq)) ^ 2 =
        (β * w_eq / τ) ^ 2 * (1 - (k - 2) ^ 2 * (edgeLossInterSmooth c' τ w_eq) ^ 2) := by
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg (β * w_eq / τ)),
    Real.sqrt_sq (div_pos (mul_pos hβ hw_pos) hτ).le]

/-- At smooth intermediate-buffer equilibrium ($n_m = 1$, $\mathsf{w}_m^* > c'_m \tau_m$), the
general intermediate-buffer intrinsic frequency `intrinsicFreqInter` for TCP Illinois evaluates to
`illinoisIntrinsicFreqInterSmooth`. -/
theorem intrinsicFreqInter_illinois_smooth {α_max β_min c' τ w_eq : ℝ}
    (hα : 0 < α_max) (hβ : 0 < β_min) (hc : 0 ≤ c') (hτ : 0 < τ) (hw : c' * τ < w_eq)
    (heq :
      IsTcpEquilibrium (illinoisWindowInc α_max) (illinoisWindowDec β_min)
        (edgeLossInterSmooth c' τ) w_eq) :
    intrinsicFreqInter (illinoisWindowInc α_max) (illinoisWindowDec β_min) c' τ 1 w_eq =
      illinoisIntrinsicFreqInterSmooth β_min τ w_eq (edgeLossInterSmooth c' τ w_eq) := by
  have hw_pos : 0 < w_eq := lt_of_le_of_lt (mul_nonneg hc hτ.le) hw
  have hinc_pos : 0 < illinoisWindowInc α_max w_eq := by
    rw [illinoisWindowInc_def]
    exact div_pos hα hw_pos
  have hdec_pos : 0 < illinoisWindowDec β_min w_eq := by
    rw [illinoisWindowDec_def]
    exact mul_pos hβ hw_pos
  have hsum_ne : illinoisWindowInc α_max w_eq + illinoisWindowDec β_min w_eq ≠ 0 :=
    (add_pos hinc_pos hdec_pos).ne'
  rw [intrinsicFreqInter_def, illinoisIntrinsicFreqInterSmooth_def,
    inter_smooth_first_term_eq_dec_div_rtt hc hτ hw hsum_ne heq,
    tcpElasticityG_illinois hα.ne' hβ.ne' hw_pos]
  have hsecond :
      illinoisWindowInc α_max w_eq *
          (2 * (illinoisWindowDec β_min w_eq /
            (illinoisWindowInc α_max w_eq + illinoisWindowDec β_min w_eq))) / τ =
        (illinoisWindowDec β_min w_eq / τ) * (2 * edgeLossInterSmooth c' τ w_eq) := by
    rw [loss_eq_of_isTcpEquilibrium heq hsum_ne]; ring
  rw [hsecond, illinoisWindowDec_def]
  have hfactor :
      (β_min * w_eq / τ) ^ 2 - (β_min * w_eq / τ * (2 * edgeLossInterSmooth c' τ w_eq)) ^ 2 =
        (β_min * w_eq / τ) ^ 2 * (1 - 4 * (edgeLossInterSmooth c' τ w_eq) ^ 2) := by
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg (β_min * w_eq / τ)),
    Real.sqrt_sq (div_pos (mul_pos hβ hw_pos) hτ).le]

/-- At smooth intermediate-buffer equilibrium ($n_m = 1$, $\mathsf{w}_m^* > c'_m \tau_m$), the
general intermediate-buffer intrinsic frequency `intrinsicFreqInter` for TCP Reno evaluates to
`renoIntrinsicFreqInterSmooth`. -/
theorem intrinsicFreqInter_reno_smooth {c' τ w_eq : ℝ}
    (hc : 0 ≤ c') (hτ : 0 < τ) (hw : c' * τ < w_eq)
    (heq : IsTcpEquilibrium renoWindowInc renoWindowDec (edgeLossInterSmooth c' τ) w_eq) :
    intrinsicFreqInter renoWindowInc renoWindowDec c' τ 1 w_eq =
      renoIntrinsicFreqInterSmooth τ w_eq (edgeLossInterSmooth c' τ w_eq) := by
  have hinc_eq : renoWindowInc = illinoisWindowInc 1 :=
    funext fun x ↦ (illinoisWindowInc_one_eq_renoWindowInc x).symm
  have hdec_eq : renoWindowDec = illinoisWindowDec (1 / 2) :=
    funext fun x ↦ (illinoisWindowDec_half_eq_renoWindowDec x).symm
  rw [hinc_eq, hdec_eq] at heq ⊢
  rw [intrinsicFreqInter_illinois_smooth zero_lt_one (by norm_num) hc hτ hw heq,
    illinoisIntrinsicFreqInterSmooth_def, renoIntrinsicFreqInterSmooth_def]
  congr 1; ring

end Papers.arxiv_2303_10220
