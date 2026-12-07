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

import Mathlib.Algebra.BigOperators.Field

/-!
# Coupled TCP Fluid Dynamics, Core Loss Models, and Phase-Oscillator Reductions

Formalization of Section 4 of Nizar Malangadan, Gaurav Raina, and Debayani Ghosh,
*Synchronisation in TCP networks with Drop-Tail Queues* (`arXiv:2303.10220v1`,
`template.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Coupled Fluid Equation & Core Loss Models**: `genTcpCoupledFluidRHS`,
  `genTcpCoupledFluidRHS_eq_genTcpFluidRHS`, `genTcpCoupledFluidRHS_zero_core`,
  `coreLossSmallBursty`, `coreLossInterBursty`.
- **General `m : Fin 2` Linearizations**: `genTcpLinearSmallCoupledRHS`,
  `hasDerivAt_genTcpCoupledFluidRHS_small_buffer`, `genTcpLinearInterCoupledRHS`,
  `hasDerivAt_genTcpCoupledFluidRHS_inter_buffer`.
- **Complex Phase-Substitution Reductions**: `smallComplexPhaseRHS`,
  `smallComplexPhase_div_ansatz`, `im_smallComplexPhaseRHS_eq_smallCoupledPhaseRHS`,
  `interComplexPhaseRHS`, `interComplexPhase_div_ansatz`,
  `im_interComplexPhaseRHS_eq_interCoupledPhaseRHS`.
- **Coupled Phase-Oscillator Models & Coupling Strengths**: `smallCoupledPhaseRHS`,
  `smallCoupledPhaseRHS_eq_im`, `couplingStrengthSmall`, `couplingStrengthSmall_pos`,
  `smallEquallyCoupledRHS`, `smallCoupledPhaseRHS_eq_smallEquallyCoupledRHS`,
  `interCoupledPhaseRHS`, `interCoupledPhaseRHS_eq_im`, `couplingStrengthInter`,
  `couplingStrengthInter_pos`, `couplingStrengthInter_one`, `interEquallyCoupledRHS`,
  `interCoupledPhaseRHS_eq_interEquallyCoupledRHS`.

## Source correspondence

- `section:coupled`, `eq:GenTCPCoupled`: `genTcpCoupledFluidRHS`,
  `genTcpCoupledFluidRHS_eq_genTcpFluidRHS`, `genTcpCoupledFluidRHS_zero_core`.
- `eq:corerouterSmall`, `eq:linearSmallCoupledMod2`, `eq:linearSmallCoupledMod3`:
  `coreLossSmallBursty`, `genTcpLinearSmallCoupledRHS`,
  `hasDerivAt_genTcpCoupledFluidRHS_small_buffer`.
- `eq:linearSmallCoupledMod1`, `eq:GenTCPlinearSmallCoupledModFinal`,
  `eq:linearSmallEquallyCoupled`, `eq:couplingStrengthSmall`: `smallComplexPhaseRHS`,
  `smallComplexPhase_div_ansatz`, `smallCoupledPhaseRHS`, `smallCoupledPhaseRHS_eq_im`,
  `im_smallComplexPhaseRHS_eq_smallCoupledPhaseRHS`, `couplingStrengthSmall`,
  `couplingStrengthSmall_pos`, `smallEquallyCoupledRHS`,
  `smallCoupledPhaseRHS_eq_smallEquallyCoupledRHS`.
- `eq:corerouterIntermediate`, `eq:GenTCPlinearIntermediateCoupledMod2`,
  `eq:GenTCPlinearIntermediateCoupledMod3`: `coreLossInterBursty`,
  `genTcpLinearInterCoupledRHS`, `hasDerivAt_genTcpCoupledFluidRHS_inter_buffer`.
- `eq:linearIntermediateCoupledMod4`, `eq:GenTCPlinearInterCoupledModFinal`,
  `eq:linearIntermediateEquallyCoupled`, `eq:couplingStrengthInter`: `interComplexPhaseRHS`,
  `interComplexPhase_div_ansatz`, `interCoupledPhaseRHS`, `interCoupledPhaseRHS_eq_im`,
  `im_interComplexPhaseRHS_eq_interCoupledPhaseRHS`, `couplingStrengthInter`,
  `couplingStrengthInter_pos`, `couplingStrengthInter_one`, `interEquallyCoupledRHS`,
  `interCoupledPhaseRHS_eq_interEquallyCoupledRHS`.
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

/-! ### Coupled Fluid Equation and Core-Router Loss Models -/

/-- Right-hand side of the coupled generalised TCP fluid equation for a flow traversing an edge
router and a shared Drop-Tail core router:
$\dot{\mathsf{w}}_m(t) = \bigl(i(\mathsf{w}_m(t))(1 - (p_m(t-\tau_m) + p_c(t,\tau_1,\tau_2))) -
d(\mathsf{w}_m(t))(p_m(t-\tau_m) + p_c(t,\tau_1,\tau_2))\bigr)\,(\mathsf{w}_m(t-\tau_m)/\tau_m)$.
-/
def genTcpCoupledFluidRHS (inc dec : ℝ → ℝ) (τ w_now w_del p_edge p_core : ℝ) : ℝ :=
  (inc w_now * (1 - (p_edge + p_core)) - dec w_now * (p_edge + p_core)) * (w_del / τ)

/-- Unfolding lemma for `genTcpCoupledFluidRHS`. -/
theorem genTcpCoupledFluidRHS_def (inc dec : ℝ → ℝ) (τ w_now w_del p_edge p_core : ℝ) :
    genTcpCoupledFluidRHS inc dec τ w_now w_del p_edge p_core =
      (inc w_now * (1 - (p_edge + p_core)) - dec w_now * (p_edge + p_core)) * (w_del / τ) := by
  rfl

/-- The coupled TCP fluid right-hand side equals the single-bottleneck fluid right-hand side
evaluated at the combined edge-plus-core loss probability $p_{\mathrm{edge}} + p_{\mathrm{core}}$.
-/
theorem genTcpCoupledFluidRHS_eq_genTcpFluidRHS (inc dec : ℝ → ℝ)
    (τ w_now w_del p_edge p_core : ℝ) :
    genTcpCoupledFluidRHS inc dec τ w_now w_del p_edge p_core =
      genTcpFluidRHS inc dec τ w_now w_del (p_edge + p_core) := by
  rw [genTcpCoupledFluidRHS_def, genTcpFluidRHS_def, mul_comm]

@[simp] theorem genTcpCoupledFluidRHS_zero_core (inc dec : ℝ → ℝ) (τ w_now w_del p_edge : ℝ) :
    genTcpCoupledFluidRHS inc dec τ w_now w_del p_edge 0 =
      genTcpFluidRHS inc dec τ w_now w_del p_edge := by
  rw [genTcpCoupledFluidRHS_eq_genTcpFluidRHS, add_zero]

/-- Core-router packet loss probability for small Drop-Tail buffers and bursty traffic:
$p_c(t,\tau_1,\tau_2) = (1/n_c)\,\bigl((\mathsf{w}_1(t-\tau_1)/\tau_1 +
\mathsf{w}_2(t-\tau_2)/\tau_2) / \widetilde{C}\bigr)^{B/n_c}$. -/
def coreLossSmallBursty (cTilde B n_c τ₁ τ₂ w₁_del w₂_del : ℝ) : ℝ :=
  (1 / n_c) * ((w₁_del / τ₁ + w₂_del / τ₂) / cTilde) ^ (B / n_c)

/-- Unfolding lemma for `coreLossSmallBursty`. -/
theorem coreLossSmallBursty_def (cTilde B n_c τ₁ τ₂ w₁_del w₂_del : ℝ) :
    coreLossSmallBursty cTilde B n_c τ₁ τ₂ w₁_del w₂_del =
      (1 / n_c) * ((w₁_del / τ₁ + w₂_del / τ₂) / cTilde) ^ (B / n_c) := by rfl

/-- Core-router packet loss probability for intermediate Drop-Tail buffers and bursty traffic:
$p_c(t,\tau_1,\tau_2) = (1/n_c)\,
\bigl(((\sum_{j=1}^2 \mathsf{w}_j(t-\tau_j)/\tau_j)^{n_c} - \widetilde{C}^{n_c}) /
(\sum_{j=1}^2 \mathsf{w}_j(t-\tau_j)/\tau_j)^{n_c}\bigr)^+$. -/
def coreLossInterBursty (cTilde n_c τ₁ τ₂ w₁_del w₂_del : ℝ) : ℝ :=
  (1 / n_c) *
    posPart (((w₁_del / τ₁ + w₂_del / τ₂) ^ n_c - cTilde ^ n_c) /
      (w₁_del / τ₁ + w₂_del / τ₂) ^ n_c)

/-- Unfolding lemma for `coreLossInterBursty`. -/
theorem coreLossInterBursty_def (cTilde n_c τ₁ τ₂ w₁_del w₂_del : ℝ) :
    coreLossInterBursty cTilde n_c τ₁ τ₂ w₁_del w₂_del =
      (1 / n_c) *
        posPart (((w₁_del / τ₁ + w₂_del / τ₂) ^ n_c - cTilde ^ n_c) /
          (w₁_del / τ₁ + w₂_del / τ₂) ^ n_c) := by rfl

/-! ### Calculus Helpers for Coupled Linearization -/

private lemma hasDerivAt_comp_affine {f : ℝ → ℝ} {w_eq dw f' : ℝ}
    (hf : HasDerivAt f f' w_eq) :
    HasDerivAt (fun ε : ℝ ↦ f (w_eq + ε * dw)) (f' * dw) 0 := by
  have h_aff : HasDerivAt (fun ε : ℝ ↦ w_eq + ε * dw) dw 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dw).const_add w_eq
  have hf0 : HasDerivAt f f' (w_eq + 0 * dw) := by simpa using hf
  exact hf0.comp (0 : ℝ) h_aff

private lemma hasDerivAt_comp_rate_sum {f : ℝ → ℝ}
    {τ₁ τ₂ w₁_eq w₂_eq dw₁_del dw₂_del f' : ℝ}
    (hf : HasDerivAt f f' (w₁_eq / τ₁ + w₂_eq / τ₂)) :
    HasDerivAt
      (fun ε : ℝ ↦ f ((w₁_eq + ε * dw₁_del) / τ₁ + (w₂_eq + ε * dw₂_del) / τ₂))
      (f' * (dw₁_del / τ₁ + dw₂_del / τ₂)) 0 := by
  have h₁ : HasDerivAt (fun ε : ℝ ↦ (w₁_eq + ε * dw₁_del) / τ₁) (dw₁_del / τ₁) 0 :=
    ((hasDerivAt_comp_affine (hasDerivAt_id w₁_eq) (dw := dw₁_del)).congr_deriv
      (one_mul _)).div_const τ₁
  have h₂ : HasDerivAt (fun ε : ℝ ↦ (w₂_eq + ε * dw₂_del) / τ₂) (dw₂_del / τ₂) 0 :=
    ((hasDerivAt_comp_affine (hasDerivAt_id w₂_eq) (dw := dw₂_del)).congr_deriv
      (one_mul _)).div_const τ₂
  have hf0 : HasDerivAt f f' ((w₁_eq + 0 * dw₁_del) / τ₁ + (w₂_eq + 0 * dw₂_del) / τ₂) := by
    simpa using hf
  exact hf0.comp (0 : ℝ) (h₁.add h₂)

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
  have h_fn :
      (fun ε : ℝ ↦ genTcpFluidRHS inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (P ε)) =
      (fun ε : ℝ ↦
        ((w_eq + ε * dw_del) / τ) *
          (inc (w_eq + ε * dw_now) * (1 - P ε) - dec (w_eq + ε * dw_now) * P ε)) :=
    funext fun ε ↦ genTcpFluidRHS_def inc dec τ (w_eq + ε * dw_now) (w_eq + ε * dw_del) (P ε)
  rw [h_fn]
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

private lemma hasDerivAt_edgeLossSmallBursty_aux {c' τ b n w_eq : ℝ}
    (hc : 0 < c') (hτ : 0 < τ) (hw : 0 < w_eq) :
    HasDerivAt (edgeLossSmallBursty c' τ b n)
      ((b / n) * edgeLossSmallBursty c' τ b n w_eq / w_eq) w_eq := by
  have hfun : edgeLossSmallBursty c' τ b n = fun w : ℝ ↦ (1 / n) * (w / (c' * τ)) ^ (b / n) :=
    funext (edgeLossSmallBursty_def c' τ b n)
  have hct : 0 < c' * τ := mul_pos hc hτ
  have hratio : 0 < w_eq / (c' * τ) := div_pos hw hct
  have h_lin : HasDerivAt (fun w : ℝ ↦ w / (c' * τ)) (1 / (c' * τ)) w_eq := by
    simpa using (hasDerivAt_id w_eq).div_const (c' * τ)
  have h_mul := (h_lin.rpow_const (p := b / n) (Or.inl hratio.ne')).const_mul (1 / n)
  rw [hfun]
  refine h_mul.congr_deriv ?_
  rw [Real.rpow_sub hratio (b / n) 1, Real.rpow_one]
  have hct_ne : c' * τ ≠ 0 := hct.ne'
  have hw_ne : w_eq ≠ 0 := hw.ne'
  field_simp

private lemma hasDerivAt_edgeLossInterBursty_aux {c' τ n w_eq : ℝ}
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

/-! ### Linearized Coupled Fluid Models for Arbitrary Flow `m : Fin 2` -/

/-- Right-hand side of the linearized coupled TCP fluid equation for small Drop-Tail buffers:
$\Delta\dot{\mathsf{w}}_m(t) = -(i(\widetilde{\mathsf{w}}_m^*)/\tau_m)\,
\bigl(g(\widetilde{\mathsf{w}}_m^*)\Delta\mathsf{w}_m(t) +
(b_m/n_m)\Delta\mathsf{w}_m(t-\tau_m)\bigr) -
\bigl((B(\widetilde{\mathsf{w}}_m^*/\tau_m)/(n_c\sum_{j=1}^2 \widetilde{\mathsf{w}}_j^*/\tau_j))\,
\sum_{j=1}^2 \Delta\mathsf{w}_j(t-\tau_j)/\tau_j -
(b_m/n_m)(\Delta\mathsf{w}_m(t-\tau_m)/\tau_m)\bigr)\,
\bigl(i(\widetilde{\mathsf{w}}_m^*)/(1 + p_m(\widetilde{\mathsf{w}}_m^*) /
p_c(\widetilde{\mathsf{w}}_1^*, \widetilde{\mathsf{w}}_2^*))\bigr)$. -/
def genTcpLinearSmallCoupledRHS (inc dec : ℝ → ℝ)
    (τ_m b_m n_m B n_c w_m_eq sum_rate_eq p_edge_eq p_core_eq
      dw_m_now dw_m_del sum_dw_rate_del : ℝ) : ℝ :=
  -(inc w_m_eq / τ_m) * (tcpElasticityG inc dec w_m_eq * dw_m_now + (b_m / n_m) * dw_m_del) -
    (((B * (w_m_eq / τ_m)) / (n_c * sum_rate_eq)) * sum_dw_rate_del -
      (b_m / n_m) * (dw_m_del / τ_m)) *
    (inc w_m_eq / (1 + p_edge_eq / p_core_eq))

/-- Unfolding lemma for `genTcpLinearSmallCoupledRHS`. -/
theorem genTcpLinearSmallCoupledRHS_def (inc dec : ℝ → ℝ)
    (τ_m b_m n_m B n_c w_m_eq sum_rate_eq p_edge_eq p_core_eq
      dw_m_now dw_m_del sum_dw_rate_del : ℝ) :
    genTcpLinearSmallCoupledRHS inc dec τ_m b_m n_m B n_c w_m_eq sum_rate_eq p_edge_eq p_core_eq
        dw_m_now dw_m_del sum_dw_rate_del =
      -(inc w_m_eq / τ_m) * (tcpElasticityG inc dec w_m_eq * dw_m_now + (b_m / n_m) * dw_m_del) -
        (((B * (w_m_eq / τ_m)) / (n_c * sum_rate_eq)) * sum_dw_rate_del -
          (b_m / n_m) * (dw_m_del / τ_m)) *
        (inc w_m_eq / (1 + p_edge_eq / p_core_eq)) := by rfl

/-- Exact calculus linearization of the coupled generalised TCP fluid model with small Drop-Tail
buffers for an arbitrary flow index $m \in \mathrm{Fin}\,2$. -/
theorem hasDerivAt_genTcpCoupledFluidRHS_small_buffer {inc dec : ℝ → ℝ}
    {c' τ b n w_eq dw_now dw_del : Fin 2 → ℝ} {cTilde B n_c : ℝ} (m : Fin 2)
    (hc' : 0 < c' m) (hτ : 0 < τ m) (hcTilde : 0 < cTilde)
    (hw : 0 < w_eq m) (hsum_rate : 0 < ∑ i : Fin 2, w_eq i / τ i)
    (hnc : n_c ≠ 0)
    (hinc : DifferentiableAt ℝ inc (w_eq m)) (hdec : DifferentiableAt ℝ dec (w_eq m))
    (hinc_ne : inc (w_eq m) ≠ 0) (hdec_ne : dec (w_eq m) ≠ 0)
    (hsum_ne : inc (w_eq m) + dec (w_eq m) ≠ 0)
    (heq :
      inc (w_eq m) *
          (1 - (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m) +
            coreLossSmallBursty cTilde B n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1))) =
        dec (w_eq m) *
          (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m) +
            coreLossSmallBursty cTilde B n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1))) :
    HasDerivAt
      (fun ε : ℝ ↦
        genTcpCoupledFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m + ε * dw_del m))
          (coreLossSmallBursty cTilde B n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1)))
      (genTcpLinearSmallCoupledRHS inc dec (τ m) (b m) (n m) B n_c (w_eq m)
        (∑ i : Fin 2, w_eq i / τ i)
        (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m))
        (coreLossSmallBursty cTilde B n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1))
        (dw_now m) (dw_del m) (∑ i : Fin 2, dw_del i / τ i)) 0 := by
  set p_e := edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m)
  set p_c := coreLossSmallBursty cTilde B n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1)
  set S_eq := ∑ i : Fin 2, w_eq i / τ i
  set dS := ∑ i : Fin 2, dw_del i / τ i
  have hS_eq : S_eq = w_eq 0 / τ 0 + w_eq 1 / τ 1 := Fin.sum_univ_two _
  have hdS_eq : dS = dw_del 0 / τ 0 + dw_del 1 / τ 1 := Fin.sum_univ_two _
  have hsum_rate' : 0 < w_eq 0 / τ 0 + w_eq 1 / τ 1 := hS_eq ▸ hsum_rate
  have h_pe :=
    hasDerivAt_comp_affine
      (hasDerivAt_edgeLossSmallBursty_aux (b := b m) (n := n m) hc' hτ hw) (dw := dw_del m)
  have h_core_eq :
      (fun ε : ℝ ↦
        coreLossSmallBursty cTilde B n_c (τ 0) (τ 1)
          (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1)) =
      (fun ε : ℝ ↦
        edgeLossSmallBursty cTilde 1 B n_c
          ((w_eq 0 + ε * dw_del 0) / τ 0 + (w_eq 1 + ε * dw_del 1) / τ 1)) := by
    ext ε
    rw [coreLossSmallBursty_def, edgeLossSmallBursty_def, mul_one]
  have h_pc_val : edgeLossSmallBursty cTilde 1 B n_c (w_eq 0 / τ 0 + w_eq 1 / τ 1) = p_c := by
    rw [edgeLossSmallBursty_def, mul_one]
    exact (coreLossSmallBursty_def _ _ _ _ _ _ _).symm
  have h_pc :
      HasDerivAt
        (fun ε : ℝ ↦
          coreLossSmallBursty cTilde B n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))
        (((B / n_c) * p_c / S_eq) * dS) 0 := by
    rw [h_core_eq, hS_eq, hdS_eq]
    simpa [h_pc_val] using
      hasDerivAt_comp_rate_sum (dw₁_del := dw_del 0) (dw₂_del := dw_del 1)
        (hasDerivAt_edgeLossSmallBursty_aux (b := B) (n := n_c) hcTilde zero_lt_one hsum_rate')
  have h_fn :
      (fun ε : ℝ ↦
        genTcpCoupledFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m + ε * dw_del m))
          (coreLossSmallBursty cTilde B n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))) =
      (fun ε : ℝ ↦
        genTcpFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossSmallBursty (c' m) (τ m) (b m) (n m) (w_eq m + ε * dw_del m) +
            coreLossSmallBursty cTilde B n_c (τ 0) (τ 1)
              (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))) := by
    ext ε
    exact genTcpCoupledFluidRHS_eq_genTcpFluidRHS _ _ _ _ _ _ _
  rw [h_fn]
  have h_traj :=
    hasDerivAt_genTcpFluidRHS_trajectory (τ := τ m) (dw_now := dw_now m) (dw_del := dw_del m)
      hinc hdec (h_pe.add h_pc) hinc_ne hdec_ne hsum_ne (by simpa [p_e, p_c] using heq)
  refine h_traj.congr_deriv ?_
  have hptot_eq : p_e + p_c = inc (w_eq m) / (inc (w_eq m) + dec (w_eq m)) :=
    eq_div_of_mul_eq hsum_ne (by linarith)
  have hpc_ne : p_c ≠ 0 := by
    rw [show p_c = (1 / n_c) * ((w_eq 0 / τ 0 + w_eq 1 / τ 1) / cTilde) ^ (B / n_c) from
      coreLossSmallBursty_def _ _ _ _ _ _ _]
    exact mul_ne_zero (one_div_ne_zero hnc)
      (Real.rpow_pos_of_pos (div_pos hsum_rate' hcTilde) (B / n_c)).ne'
  have h_core_factor :
      inc (w_eq m) / (1 + p_e / p_c) = (inc (w_eq m) + dec (w_eq m)) * p_c := by
    have h1 : 1 + p_e / p_c = (p_e + p_c) / p_c := by
      rw [add_div, div_self hpc_ne, add_comm]
    rw [h1, div_div_eq_mul_div, hptot_eq]
    field_simp
  have h_edge_factor :
      (inc (w_eq m) + dec (w_eq m)) * p_e = inc (w_eq m) - (inc (w_eq m) + dec (w_eq m)) * p_c := by
    have h1 : (inc (w_eq m) + dec (w_eq m)) * (p_e + p_c) = inc (w_eq m) := by
      rw [hptot_eq, mul_div_cancel₀ _ hsum_ne]
    linarith
  rw [genTcpLinearSmallCoupledRHS_def, h_core_factor]
  have hw_ne : w_eq m ≠ 0 := hw.ne'
  have hτ_ne : τ m ≠ 0 := hτ.ne'
  have hS_ne : S_eq ≠ 0 := hsum_rate.ne'
  calc
    -(inc (w_eq m) / τ m) * (tcpElasticityG inc dec (w_eq m) * dw_now m) -
        (w_eq m / τ m) * (inc (w_eq m) + dec (w_eq m)) *
          (((b m / n m) * p_e / w_eq m) * dw_del m + ((B / n_c) * p_c / S_eq) * dS)
      = -(inc (w_eq m) / τ m) * (tcpElasticityG inc dec (w_eq m) * dw_now m) -
          ((inc (w_eq m) + dec (w_eq m)) * p_e) *
            ((w_eq m / τ m) * ((b m / n m) / w_eq m * dw_del m)) -
          ((inc (w_eq m) + dec (w_eq m)) * p_c) *
            ((w_eq m / τ m) * ((B / n_c) / S_eq * dS)) := by
      ring
    _ = -(inc (w_eq m) / τ m) *
          (tcpElasticityG inc dec (w_eq m) * dw_now m + (b m / n m) * dw_del m) -
        (((B * (w_eq m / τ m)) / (n_c * S_eq)) * dS - (b m / n m) * (dw_del m / τ m)) *
          ((inc (w_eq m) + dec (w_eq m)) * p_c) := by
      rw [h_edge_factor]
      field_simp
      ring

/-- Right-hand side of the linearized coupled TCP fluid equation for intermediate Drop-Tail
buffers:
$\Delta\dot{\mathsf{w}}_m(t) = -(i(\widetilde{\mathsf{w}}_m^*)g(\widetilde{\mathsf{w}}_m^*)/\tau_m)
\Delta\mathsf{w}_m(t) - (i(\widetilde{\mathsf{w}}_m^*) + d(\widetilde{\mathsf{w}}_m^*))\,
\bigl(((c'_m)^{n_m}\tau_m^{n_m-1}/(\widetilde{\mathsf{w}}_m^*)^{n_m})\Delta\mathsf{w}_m(t-\tau_m)
+ (\widetilde{C}^{n_c}(\widetilde{\mathsf{w}}_m^*/\tau_m) /
(\sum_{j=1}^2 \widetilde{\mathsf{w}}_j^*/\tau_j)^{n_c+1})\,
\sum_{j=1}^2 \Delta\mathsf{w}_j(t-\tau_j)/\tau_j\bigr)$. -/
def genTcpLinearInterCoupledRHS (inc dec : ℝ → ℝ)
    (c'_m τ_m n_m cTilde n_c w_m_eq sum_rate_eq dw_m_now dw_m_del sum_dw_rate_del : ℝ) : ℝ :=
  -(inc w_m_eq * tcpElasticityG inc dec w_m_eq / τ_m) * dw_m_now -
    (inc w_m_eq + dec w_m_eq) *
      ((c'_m ^ n_m * τ_m ^ (n_m - 1) / w_m_eq ^ n_m) * dw_m_del +
        (cTilde ^ n_c * (w_m_eq / τ_m) / sum_rate_eq ^ (n_c + 1)) * sum_dw_rate_del)

/-- Unfolding lemma for `genTcpLinearInterCoupledRHS`. -/
theorem genTcpLinearInterCoupledRHS_def (inc dec : ℝ → ℝ)
    (c'_m τ_m n_m cTilde n_c w_m_eq sum_rate_eq dw_m_now dw_m_del sum_dw_rate_del : ℝ) :
    genTcpLinearInterCoupledRHS inc dec c'_m τ_m n_m cTilde n_c w_m_eq sum_rate_eq
        dw_m_now dw_m_del sum_dw_rate_del =
      -(inc w_m_eq * tcpElasticityG inc dec w_m_eq / τ_m) * dw_m_now -
        (inc w_m_eq + dec w_m_eq) *
          ((c'_m ^ n_m * τ_m ^ (n_m - 1) / w_m_eq ^ n_m) * dw_m_del +
            (cTilde ^ n_c * (w_m_eq / τ_m) / sum_rate_eq ^ (n_c + 1)) * sum_dw_rate_del) := by rfl

/-- Exact calculus linearization of the coupled generalised TCP fluid model with intermediate
Drop-Tail buffers for an arbitrary flow index $m \in \mathrm{Fin}\,2$. -/
theorem hasDerivAt_genTcpCoupledFluidRHS_inter_buffer {inc dec : ℝ → ℝ}
    {c' τ n w_eq dw_now dw_del : Fin 2 → ℝ} {cTilde n_c : ℝ} (m : Fin 2)
    (hc' : 0 < c' m) (hτ : 0 < τ m) (hnm : 0 < n m) (hgt_edge : c' m * τ m < w_eq m)
    (hcTilde : 0 < cTilde) (hnc : 0 < n_c) (hgt_core : cTilde < ∑ i : Fin 2, w_eq i / τ i)
    (hinc : DifferentiableAt ℝ inc (w_eq m)) (hdec : DifferentiableAt ℝ dec (w_eq m))
    (hinc_ne : inc (w_eq m) ≠ 0) (hdec_ne : dec (w_eq m) ≠ 0)
    (hsum_ne : inc (w_eq m) + dec (w_eq m) ≠ 0)
    (heq :
      inc (w_eq m) *
          (1 - (edgeLossInterBursty (c' m) (τ m) (n m) (w_eq m) +
            coreLossInterBursty cTilde n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1))) =
        dec (w_eq m) *
          (edgeLossInterBursty (c' m) (τ m) (n m) (w_eq m) +
            coreLossInterBursty cTilde n_c (τ 0) (τ 1) (w_eq 0) (w_eq 1))) :
    HasDerivAt
      (fun ε : ℝ ↦
        genTcpCoupledFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossInterBursty (c' m) (τ m) (n m) (w_eq m + ε * dw_del m))
          (coreLossInterBursty cTilde n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1)))
      (genTcpLinearInterCoupledRHS inc dec (c' m) (τ m) (n m) cTilde n_c (w_eq m)
        (∑ i : Fin 2, w_eq i / τ i)
        (dw_now m) (dw_del m) (∑ i : Fin 2, dw_del i / τ i)) 0 := by
  set S_eq := ∑ i : Fin 2, w_eq i / τ i
  set dS := ∑ i : Fin 2, dw_del i / τ i
  have hS_eq : S_eq = w_eq 0 / τ 0 + w_eq 1 / τ 1 := Fin.sum_univ_two _
  have hdS_eq : dS = dw_del 0 / τ 0 + dw_del 1 / τ 1 := Fin.sum_univ_two _
  have hw : 0 < w_eq m := lt_trans (mul_pos hc' hτ) hgt_edge
  have hS_pos : 0 < S_eq := lt_trans hcTilde hgt_core
  have hgt_core' : cTilde < w_eq 0 / τ 0 + w_eq 1 / τ 1 := hS_eq ▸ hgt_core
  have h_pe :=
    hasDerivAt_comp_affine
      (hasDerivAt_edgeLossInterBursty_aux hc' hτ hnm hgt_edge) (dw := dw_del m)
  have h_core_eq :
      (fun ε : ℝ ↦
        coreLossInterBursty cTilde n_c (τ 0) (τ 1)
          (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1)) =
      (fun ε : ℝ ↦
        edgeLossInterBursty cTilde 1 n_c
          ((w_eq 0 + ε * dw_del 0) / τ 0 + (w_eq 1 + ε * dw_del 1) / τ 1)) := by
    ext ε
    rw [coreLossInterBursty_def, edgeLossInterBursty_def, Real.one_rpow, mul_one]
  have h_pc :
      HasDerivAt
        (fun ε : ℝ ↦
          coreLossInterBursty cTilde n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))
        ((cTilde ^ n_c / S_eq ^ (n_c + 1)) * dS) 0 := by
    rw [h_core_eq, hS_eq, hdS_eq]
    have hc_comp :=
      hasDerivAt_comp_rate_sum (dw₁_del := dw_del 0) (dw₂_del := dw_del 1)
        (hasDerivAt_edgeLossInterBursty_aux hcTilde zero_lt_one hnc (by simpa using hgt_core'))
    refine hc_comp.congr_deriv ?_
    simp only [Real.one_rpow, mul_one]
    have hS_pos' : 0 < w_eq 0 / τ 0 + w_eq 1 / τ 1 := hS_eq ▸ hS_pos
    rw [Real.rpow_add_one hS_pos'.ne' n_c, mul_comm ((w_eq 0 / τ 0 + w_eq 1 / τ 1) ^ n_c) _]
  have h_fn :
      (fun ε : ℝ ↦
        genTcpCoupledFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossInterBursty (c' m) (τ m) (n m) (w_eq m + ε * dw_del m))
          (coreLossInterBursty cTilde n_c (τ 0) (τ 1)
            (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))) =
      (fun ε : ℝ ↦
        genTcpFluidRHS inc dec (τ m) (w_eq m + ε * dw_now m) (w_eq m + ε * dw_del m)
          (edgeLossInterBursty (c' m) (τ m) (n m) (w_eq m + ε * dw_del m) +
            coreLossInterBursty cTilde n_c (τ 0) (τ 1)
              (w_eq 0 + ε * dw_del 0) (w_eq 1 + ε * dw_del 1))) := by
    ext ε
    exact genTcpCoupledFluidRHS_eq_genTcpFluidRHS _ _ _ _ _ _ _
  rw [h_fn]
  have h_traj :=
    hasDerivAt_genTcpFluidRHS_trajectory (τ := τ m) (dw_now := dw_now m) (dw_del := dw_del m)
      hinc hdec (h_pe.add h_pc) hinc_ne hdec_ne hsum_ne (by simpa using heq)
  refine h_traj.congr_deriv ?_
  have hw_ne : w_eq m ≠ 0 := hw.ne'
  have hτ_ne : τ m ≠ 0 := hτ.ne'
  rw [genTcpLinearInterCoupledRHS_def, Real.rpow_sub_one hτ_ne (n m)]
  field_simp

/-! ### Complex Phase-Substitution Reductions -/

private lemma exp_I_div_exp_I (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) / Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) := by
  rw [← Complex.exp_sub, Complex.ofReal_sub, mul_sub]

private lemma im_exp_I_mul_ofReal (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re]

private lemma sum_exp_div_ansatz (τ r : Fin 2 → ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    (∑ j : Fin 2,
        ((r j : ℂ) * Complex.exp (Complex.I * (θ j (t - τ j) : ℂ))) / (τ j : ℂ)) /
      ((r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))) =
    ∑ j : Fin 2,
      ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
        ((τ j * r m : ℝ) : ℂ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← exp_I_div_exp_I, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Right-hand side of the complex coupled phase equation in the small-buffer regime obtained by
substituting $\Delta\mathsf{w}_j(s) = r_j e^{\mathrm{i}\theta_j(s)}$ into the linearized coupled
fluid equation and dividing by $r_m e^{\mathrm{i}\theta_m(t)}$:
$$\mathrm{i}\dot{\theta}_m(t) = -\frac{i(\mathsf{w}_m^*)}{\tau_m}\Bigl(g(\mathsf{w}_m^*) +
\frac{b_m}{n_m} e^{\mathrm{i}(\theta_m(t - \tau_m) - \theta_m(t))}\Bigr) -
\Biggl(\frac{B \mathsf{w}_m^* / \tau_m}{n_c \sum_{j=1}^2 \mathsf{w}_j^* / \tau_j}
\sum_{j=1}^2 \frac{r_j e^{\mathrm{i}(\theta_j(t - \tau_j) - \theta_m(t))}}{\tau_j r_m} -
\frac{b_m}{n_m} \frac{e^{\mathrm{i}(\theta_m(t - \tau_m) - \theta_m(t))}}{\tau_m}\Biggr)
\frac{i(\mathsf{w}_m^*)}{1 + p_m(\mathsf{w}_m^*) / p_c(\mathsf{w}_1^*, \mathsf{w}_2^*)}.$$ -/
def smallComplexPhaseRHS
    (τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (g inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℂ :=
  -((inc m / τ m : ℝ) : ℂ) *
      ((g m : ℂ) +
        ((b m / n_e m : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ))) -
    ((((B * (w_eq m / τ m)) / (n_c * ∑ j : Fin 2, w_eq j / τ j) : ℝ) : ℂ) *
        ∑ j : Fin 2,
          ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
            ((τ j * r m : ℝ) : ℂ) -
      ((b m / n_e m : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) / (τ m : ℂ))) *
    ((inc m / (1 + p_edge m / p_core) : ℝ) : ℂ)

/-- Definitional unfolding of `smallComplexPhaseRHS`. -/
theorem smallComplexPhaseRHS_def
    (τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (g inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    smallComplexPhaseRHS τ r w_eq b n_e B n_c g inc p_edge p_core θ m t =
      -((inc m / τ m : ℝ) : ℂ) *
          ((g m : ℂ) +
            ((b m / n_e m : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ))) -
        ((((B * (w_eq m / τ m)) / (n_c * ∑ j : Fin 2, w_eq j / τ j) : ℝ) : ℂ) *
            ∑ j : Fin 2,
              ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
                ((τ j * r m : ℝ) : ℂ) -
          ((b m / n_e m : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) / (τ m : ℂ))) *
        ((inc m / (1 + p_edge m / p_core) : ℝ) : ℂ) := by rfl

/-- Dividing the complexified small-buffer linearized coupled fluid right-hand side evaluated at the
harmonic ansatz $\Delta\mathsf{w}_j(s) = r_j e^{\mathrm{i}\theta_j(s)}$ by
$r_m e^{\mathrm{i}\theta_m(t)}$ (for $r_m \ne 0$) yields `smallComplexPhaseRHS`. -/
theorem smallComplexPhase_div_ansatz
    (τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (g inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) (hr : r m ≠ 0) :
    (-((inc m / τ m : ℝ) : ℂ) *
        ((g m : ℂ) * ((r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))) +
          ((b m / n_e m : ℝ) : ℂ) *
            ((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ)))) -
      ((((B * (w_eq m / τ m)) / (n_c * ∑ j : Fin 2, w_eq j / τ j) : ℝ) : ℂ) *
          ∑ j : Fin 2,
            ((r j : ℂ) * Complex.exp (Complex.I * (θ j (t - τ j) : ℂ))) / (τ j : ℂ) -
        ((b m / n_e m : ℝ) : ℂ) *
          (((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ))) / (τ m : ℂ))) *
      ((inc m / (1 + p_edge m / p_core) : ℝ) : ℂ)) /
        ((r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))) =
    smallComplexPhaseRHS τ r w_eq b n_e B n_c g inc p_edge p_core θ m t := by
  set D : ℂ := (r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))
  have hrC : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp : Complex.exp (Complex.I * (θ m t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hD : D ≠ 0 := mul_ne_zero hrC hexp
  have hterm1 :
      ((g m : ℂ) * D +
          ((b m / n_e m : ℝ) : ℂ) *
            ((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ)))) / D =
        (g m : ℂ) +
          ((b m / n_e m : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) := by
    rw [add_div, mul_div_cancel_right₀ _ hD, mul_div_assoc]
    congr 2
    rw [show D = (r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ)) from rfl,
      mul_div_mul_left _ _ hrC, exp_I_div_exp_I]
  have hself :
      (((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ))) / (τ m : ℂ)) / D =
        Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) / (τ m : ℂ) := by
    rw [← exp_I_div_exp_I]
    simp only [D, div_eq_mul_inv, mul_inv]
    calc
      (r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ)) * (τ m : ℂ)⁻¹ *
          ((r m : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ m t : ℂ)))⁻¹)
        = ((r m : ℂ) * (r m : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (θ m (t - τ m) : ℂ)) *
              (Complex.exp (Complex.I * (θ m t : ℂ)))⁻¹) * (τ m : ℂ)⁻¹ := by ring
      _ = Complex.exp (Complex.I * (θ m (t - τ m) : ℂ)) *
            (Complex.exp (Complex.I * (θ m t : ℂ)))⁻¹ * (τ m : ℂ)⁻¹ := by
        rw [mul_inv_cancel₀ hrC, one_mul]
  rw [smallComplexPhaseRHS_def, sub_div, mul_div_assoc _ _ D, hterm1]
  congr 1
  rw [mul_div_right_comm, sub_div, mul_div_assoc _ _ D, sum_exp_div_ansatz, mul_div_assoc _ _ D,
    hself]

/-- Right-hand side of the complex coupled phase equation in the intermediate-buffer regime
obtained by substituting $\Delta\mathsf{w}_j(s) = r_j e^{\mathrm{i}\theta_j(s)}$ into the
linearized coupled fluid equation and dividing by $r_m e^{\mathrm{i}\theta_m(t)}$:
$$\mathrm{i}\dot{\theta}_m(t) = -\frac{i(\mathsf{w}_m^*) g(\mathsf{w}_m^*)}{\tau_m} -
\frac{(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))(c'_m)^{n_m}\tau_m^{n_m-1}}{(\mathsf{w}_m^*)^{n_m}}
e^{\mathrm{i}(\theta_m(t - \tau_m) - \theta_m(t))} -
\frac{(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))\widetilde{C}^{n_c}\mathsf{w}_m^*/\tau_m}
{(\sum_{j=1}^2 \mathsf{w}_j^*/\tau_j)^{n_c + 1}}
\sum_{j=1}^2 \frac{r_j e^{\mathrm{i}(\theta_j(t - \tau_j) - \theta_m(t))}}{\tau_j r_m}.$$ -/
def interComplexPhaseRHS
    (c' τ r w_eq n_e g inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℂ :=
  -((inc m * g m / τ m : ℝ) : ℂ) -
    (((inc m + dec m) * c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) -
    ((((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
        (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) *
      ∑ j : Fin 2,
        ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
          ((τ j * r m : ℝ) : ℂ)

/-- Definitional unfolding of `interComplexPhaseRHS`. -/
theorem interComplexPhaseRHS_def
    (c' τ r w_eq n_e g inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    interComplexPhaseRHS c' τ r w_eq n_e g inc dec cTilde n_c θ m t =
      -((inc m * g m / τ m : ℝ) : ℂ) -
        (((inc m + dec m) * c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) -
        ((((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
            (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) *
          ∑ j : Fin 2,
            ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
              ((τ j * r m : ℝ) : ℂ) := by rfl

/-- Dividing the complexified intermediate-buffer linearized coupled fluid right-hand side
evaluated at the harmonic ansatz $\Delta\mathsf{w}_j(s) = r_j e^{\mathrm{i}\theta_j(s)}$ by
$r_m e^{\mathrm{i}\theta_m(t)}$ (for $r_m \ne 0$) yields `interComplexPhaseRHS`. -/
theorem interComplexPhase_div_ansatz
    (c' τ r w_eq n_e g inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) (hr : r m ≠ 0) :
    (-((inc m * g m / τ m : ℝ) : ℂ) *
        ((r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))) -
      ((inc m + dec m : ℝ) : ℂ) *
        (((c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
            ((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ))) +
          ((cTilde ^ n_c * (w_eq m / τ m) /
              (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) *
            ∑ j : Fin 2,
              ((r j : ℂ) * Complex.exp (Complex.I * (θ j (t - τ j) : ℂ))) / (τ j : ℂ))) /
        ((r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))) =
    interComplexPhaseRHS c' τ r w_eq n_e g inc dec cTilde n_c θ m t := by
  set D : ℂ := (r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ))
  have hrC : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp : Complex.exp (Complex.I * (θ m t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hD : D ≠ 0 := mul_ne_zero hrC hexp
  have hself :
      ((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ))) / D =
        Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) := by
    rw [show D = (r m : ℂ) * Complex.exp (Complex.I * (θ m t : ℂ)) from rfl,
      mul_div_mul_left _ _ hrC, exp_I_div_exp_I]
  have hc1 :
      (((inc m + dec m) * c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) =
        ((inc m + dec m : ℝ) : ℂ) *
          ((c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  have hc2 :
      ((((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
          (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) =
        ((inc m + dec m : ℝ) : ℂ) *
          ((cTilde ^ n_c * (w_eq m / τ m) /
              (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  have hinner :
      (((c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
          ((r m : ℂ) * Complex.exp (Complex.I * (θ m (t - τ m) : ℂ))) +
        ((cTilde ^ n_c * (w_eq m / τ m) /
            (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) *
          ∑ j : Fin 2,
            ((r j : ℂ) * Complex.exp (Complex.I * (θ j (t - τ j) : ℂ))) / (τ j : ℂ)) / D =
      ((c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) +
        ((cTilde ^ n_c * (w_eq m / τ m) /
            (∑ j : Fin 2, w_eq j / τ j) ^ (n_c + 1) : ℝ) : ℂ) *
          ∑ j : Fin 2,
            ((r j : ℂ) * Complex.exp (Complex.I * ((θ j (t - τ j) - θ m t : ℝ) : ℂ))) /
              ((τ j * r m : ℝ) : ℂ) := by
    rw [add_div, mul_div_assoc _ _ D, hself, mul_div_assoc _ _ D, sum_exp_div_ansatz]
  rw [interComplexPhaseRHS_def, sub_div, mul_div_cancel_right₀ _ hD, mul_div_assoc _ _ D, hinner,
    hc1, hc2]
  ring

/-! ### Coupled Phase-Oscillator Models and Equally Coupled Reductions -/

/-- Right-hand side of the coupled phase-oscillator model for two sets of generalised TCP flows
sharing a small Drop-Tail core buffer:
$$\dot{\theta}_m(t) = \omega_m - \Biggl(\frac{B \mathsf{w}_m^* / \tau_m}
{n_c \sum_{j=1}^2 \mathsf{w}_j^* / \tau_j}
\sum_{j=1}^2 \frac{r_j \sin(\theta_j(t - \tau_j) - \theta_m(t))}{\tau_j r_m}
- \frac{b_m}{n_m} \frac{\sin(\theta_m(t - \tau_m) - \theta_m(t))}{\tau_m}\Biggr)
\frac{i(\mathsf{w}_m^*)}{1 + p_m(\mathsf{w}_m^*) / p_c(\mathsf{w}_1^*, \mathsf{w}_2^*)}.$$ -/
def smallCoupledPhaseRHS
    (ω τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  ω m -
    (((B * (w_eq m / τ m)) / (n_c * ∑ i : Fin 2, w_eq i / τ i)) *
        ∑ i : Fin 2, (r i * Real.sin (θ i (t - τ i) - θ m t)) / (τ i * r m) -
      (b m / n_e m) * (Real.sin (θ m (t - τ m) - θ m t) / τ m)) *
    (inc m / (1 + p_edge m / p_core))

/-- Definitional unfolding of `smallCoupledPhaseRHS`. -/
theorem smallCoupledPhaseRHS_def
    (ω τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    smallCoupledPhaseRHS ω τ r w_eq b n_e B n_c inc p_edge p_core θ m t =
      ω m -
        (((B * (w_eq m / τ m)) / (n_c * ∑ i : Fin 2, w_eq i / τ i)) *
            ∑ i : Fin 2, (r i * Real.sin (θ i (t - τ i) - θ m t)) / (τ i * r m) -
          (b m / n_e m) * (Real.sin (θ m (t - τ m) - θ m t) / τ m)) *
        (inc m / (1 + p_edge m / p_core)) := by rfl

/-- Taking the imaginary part of the right-hand side of the fast-time weakly coupled complex phase
equation in the small-buffer regime yields `smallCoupledPhaseRHS`. -/
theorem smallCoupledPhaseRHS_eq_im
    (ω τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    (Complex.I * (ω m : ℂ) -
      ((((B * (w_eq m / τ m)) / (n_c * ∑ i : Fin 2, w_eq i / τ i) : ℝ) : ℂ) *
          ∑ i : Fin 2,
            ((r i : ℂ) * Complex.exp (Complex.I * ((θ i (t - τ i) - θ m t : ℝ) : ℂ))) /
              ((τ i * r m : ℝ) : ℂ) -
        ((b m / n_e m : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) / (τ m : ℂ))) *
      ((inc m / (1 + p_edge m / p_core) : ℝ) : ℂ)).im =
    smallCoupledPhaseRHS ω τ r w_eq b n_e B n_c inc p_edge p_core θ m t := by
  rw [smallCoupledPhaseRHS_def]
  simp only [Fin.sum_univ_two, Complex.sub_im, Complex.mul_im, Complex.add_im,
    Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    im_exp_I_mul_ofReal, zero_mul, mul_zero, one_mul, add_zero, zero_add]

/-- Substituting the uncoupled small-buffer phase identity for the leading term of
`smallComplexPhaseRHS` and taking the imaginary part yields `smallCoupledPhaseRHS`. -/
theorem im_smallComplexPhaseRHS_eq_smallCoupledPhaseRHS
    (ω τ r w_eq b n_e : Fin 2 → ℝ) (B n_c : ℝ) (g inc p_edge : Fin 2 → ℝ) (p_core : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ)
    (h_uncoupled :
      -((inc m / τ m : ℝ) : ℂ) *
          ((g m : ℂ) +
            ((b m / n_e m : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ))) =
        Complex.I * (ω m : ℂ)) :
    (smallComplexPhaseRHS τ r w_eq b n_e B n_c g inc p_edge p_core θ m t).im =
      smallCoupledPhaseRHS ω τ r w_eq b n_e B n_c inc p_edge p_core θ m t := by
  rw [smallComplexPhaseRHS_def, h_uncoupled]
  exact smallCoupledPhaseRHS_eq_im ω τ r w_eq b n_e B n_c inc p_edge p_core θ m t

/-- Small-buffer coupling strength
$$K_s = \frac{i(\mathsf{w}^*)}{\tau (1 + p(\mathsf{w}^*) / p_c(\mathsf{w}^*, \mathsf{w}^*))}$$
for equally coupled generalised TCP flows sharing a small Drop-Tail core buffer. -/
def couplingStrengthSmall (inc_eq τ p_edge_eq p_core_eq : ℝ) : ℝ :=
  inc_eq / (τ * (1 + p_edge_eq / p_core_eq))

/-- Definitional unfolding of `couplingStrengthSmall`. -/
theorem couplingStrengthSmall_def (inc_eq τ p_edge_eq p_core_eq : ℝ) :
    couplingStrengthSmall inc_eq τ p_edge_eq p_core_eq =
      inc_eq / (τ * (1 + p_edge_eq / p_core_eq)) := by rfl

/-- The small-buffer coupling strength $K_s$ is strictly positive whenever the equilibrium
window-increase rate $i(\mathsf{w}^*)$, round-trip delay $\tau$, and core packet loss $p_c$ are
strictly positive and edge packet loss $p(\mathsf{w}^*)$ is nonnegative. -/
theorem couplingStrengthSmall_pos {inc_eq τ p_edge_eq p_core_eq : ℝ}
    (hinc : 0 < inc_eq) (hτ : 0 < τ) (hpedge : 0 ≤ p_edge_eq) (hpcore : 0 < p_core_eq) :
    0 < couplingStrengthSmall inc_eq τ p_edge_eq p_core_eq := by
  rw [couplingStrengthSmall_def]
  have hdiv : 0 ≤ p_edge_eq / p_core_eq := div_nonneg hpedge hpcore.le
  exact div_pos hinc (mul_pos hτ (by linarith))

/-- Right-hand side of the small-buffer coupled phase-oscillator model for equally coupled TCP
flows:
$$\dot{\theta}_m(t) = \omega_m
- \frac{B}{2 n_c} K_s \sum_{j=1}^2 \sin(\theta_j(t - \tau_j) - \theta_m(t))
+ \frac{b}{n_e} K_s \sin(\theta_m(t - \tau_m) - \theta_m(t)).$$ -/
def smallEquallyCoupledRHS
    (ω τ : Fin 2 → ℝ) (B n_c b n_e K_s : ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  ω m - (B / (2 * n_c)) * K_s * (∑ i : Fin 2, Real.sin (θ i (t - τ i) - θ m t)) +
    (b / n_e) * K_s * Real.sin (θ m (t - τ m) - θ m t)

/-- Definitional unfolding of `smallEquallyCoupledRHS`. -/
theorem smallEquallyCoupledRHS_def
    (ω τ : Fin 2 → ℝ) (B n_c b n_e K_s : ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    smallEquallyCoupledRHS ω τ B n_c b n_e K_s θ m t =
      ω m - (B / (2 * n_c)) * K_s * (∑ i : Fin 2, Real.sin (θ i (t - τ i) - θ m t)) +
        (b / n_e) * K_s * Real.sin (θ m (t - τ m) - θ m t) := by rfl

/-- When the two sets of TCP flows have symmetric parameters ($b_m = b_0$, $n_m = n_{e,0}$,
$\tau_m = \tau_0$, $\mathsf{w}_m^* = w_0$, $r_m = r_0$, $i(\mathsf{w}_m^*) = i_0$,
$p_m(\mathsf{w}_m^*) = p_0$), the general small-buffer coupled phase-oscillator model reduces to
`smallEquallyCoupledRHS` with coupling strength
$K_s = \mathrm{couplingStrengthSmall}(i_0, \tau_0, p_0, p_c)$. -/
theorem smallCoupledPhaseRHS_eq_smallEquallyCoupledRHS
    (ω : Fin 2 → ℝ) {τ₀ r₀ w₀ : ℝ} (b₀ n_e₀ B n_c inc₀ p₀ p_core : ℝ)
    (hτ : τ₀ ≠ 0) (hw : w₀ ≠ 0) (hr : r₀ ≠ 0)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    smallCoupledPhaseRHS ω (fun _ ↦ τ₀) (fun _ ↦ r₀) (fun _ ↦ w₀) (fun _ ↦ b₀) (fun _ ↦ n_e₀)
      B n_c (fun _ ↦ inc₀) (fun _ ↦ p₀) p_core θ m t =
    smallEquallyCoupledRHS ω (fun _ ↦ τ₀) B n_c b₀ n_e₀
      (couplingStrengthSmall inc₀ τ₀ p₀ p_core) θ m t := by
  rw [smallCoupledPhaseRHS_def, smallEquallyCoupledRHS_def, couplingStrengthSmall_def]
  have hwτ : w₀ / τ₀ ≠ 0 := div_ne_zero hw hτ
  have hB :
      (B * (w₀ / τ₀)) / (n_c * ∑ _i : Fin 2, w₀ / τ₀) = B / (2 * n_c) := by
    rw [Fin.sum_univ_two]
    have h2 : n_c * (w₀ / τ₀ + w₀ / τ₀) = (2 * n_c) * (w₀ / τ₀) := by ring
    rw [h2, mul_div_mul_right B (2 * n_c) hwτ]
  have hsum :
      (∑ i : Fin 2, (r₀ * Real.sin (θ i (t - τ₀) - θ m t)) / (τ₀ * r₀)) =
        (∑ i : Fin 2, Real.sin (θ i (t - τ₀) - θ m t)) / τ₀ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm τ₀ r₀, mul_div_mul_left _ _ hr]
  have hK : inc₀ / (τ₀ * (1 + p₀ / p_core)) = (inc₀ / τ₀) / (1 + p₀ / p_core) :=
    (div_div inc₀ τ₀ (1 + p₀ / p_core)).symm
  rw [hB, hsum, hK]
  ring

/-- Right-hand side of the coupled phase-oscillator model for two sets of generalised TCP flows
sharing an intermediate Drop-Tail core buffer:
$$\dot{\theta}_m(t) = \omega_m - \frac{(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))
\widetilde{C}^{n_c} \mathsf{w}_m^* / \tau_m}
{\bigl(\sum_{j=1}^2 \mathsf{w}_j^* / \tau_j\bigr)^{n_c + 1}}
\sum_{j=1}^2 \frac{r_j \sin(\theta_j(t - \tau_j) - \theta_m(t))}{\tau_j r_m}.$$ -/
def interCoupledPhaseRHS
    (ω τ r w_eq inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  ω m -
    (((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
        (∑ i : Fin 2, w_eq i / τ i) ^ (n_c + 1)) *
      ∑ i : Fin 2, (r i * Real.sin (θ i (t - τ i) - θ m t)) / (τ i * r m)

/-- Definitional unfolding of `interCoupledPhaseRHS`. -/
theorem interCoupledPhaseRHS_def
    (ω τ r w_eq inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    interCoupledPhaseRHS ω τ r w_eq inc dec cTilde n_c θ m t =
      ω m -
        (((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
            (∑ i : Fin 2, w_eq i / τ i) ^ (n_c + 1)) *
          ∑ i : Fin 2, (r i * Real.sin (θ i (t - τ i) - θ m t)) / (τ i * r m) := by rfl

/-- Taking the imaginary part of the right-hand side of the fast-time weakly coupled complex phase
equation in the intermediate-buffer regime yields `interCoupledPhaseRHS`. -/
theorem interCoupledPhaseRHS_eq_im
    (ω τ r w_eq inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    (Complex.I * (ω m : ℂ) -
      (((((inc m + dec m) * cTilde ^ n_c * (w_eq m / τ m)) /
          (∑ i : Fin 2, w_eq i / τ i) ^ (n_c + 1) : ℝ) : ℂ) *
        ∑ i : Fin 2,
          ((r i : ℂ) * Complex.exp (Complex.I * ((θ i (t - τ i) - θ m t : ℝ) : ℂ))) /
            ((τ i * r m : ℝ) : ℂ))).im =
    interCoupledPhaseRHS ω τ r w_eq inc dec cTilde n_c θ m t := by
  rw [interCoupledPhaseRHS_def]
  simp only [Fin.sum_univ_two, Complex.sub_im, Complex.mul_im, Complex.add_im,
    Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    im_exp_I_mul_ofReal, zero_mul, mul_zero, one_mul, add_zero, zero_add]

/-- Substituting the uncoupled intermediate-buffer phase identity for the leading terms of
`interComplexPhaseRHS` and taking the imaginary part yields `interCoupledPhaseRHS`. -/
theorem im_interComplexPhaseRHS_eq_interCoupledPhaseRHS
    (ω c' τ r w_eq n_e g inc dec : Fin 2 → ℝ) (cTilde n_c : ℝ)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ)
    (h_uncoupled :
      -((inc m * g m / τ m : ℝ) : ℂ) -
          (((inc m + dec m) * c' m ^ n_e m * τ m ^ (n_e m - 1) / w_eq m ^ n_e m : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ m (t - τ m) - θ m t : ℝ) : ℂ)) =
        Complex.I * (ω m : ℂ)) :
    (interComplexPhaseRHS c' τ r w_eq n_e g inc dec cTilde n_c θ m t).im =
      interCoupledPhaseRHS ω τ r w_eq inc dec cTilde n_c θ m t := by
  rw [interComplexPhaseRHS_def, h_uncoupled]
  exact interCoupledPhaseRHS_eq_im ω τ r w_eq inc dec cTilde n_c θ m t

/-- Intermediate-buffer coupling strength
$$K_i = \frac{(i(\mathsf{w}^*) + d(\mathsf{w}^*)) \widetilde{C}^{n_c}}
{2^{n_c + 1} (\mathsf{w}^*)^{n_c} \tau^{1 - n_c}}$$
for equally coupled generalised TCP flows sharing an intermediate Drop-Tail core buffer. -/
def couplingStrengthInter (inc_eq dec_eq cTilde n_c τ w_eq : ℝ) : ℝ :=
  ((inc_eq + dec_eq) * cTilde ^ n_c) / (2 ^ (n_c + 1) * w_eq ^ n_c * τ ^ (1 - n_c))

/-- Definitional unfolding of `couplingStrengthInter`. -/
theorem couplingStrengthInter_def (inc_eq dec_eq cTilde n_c τ w_eq : ℝ) :
    couplingStrengthInter inc_eq dec_eq cTilde n_c τ w_eq =
      ((inc_eq + dec_eq) * cTilde ^ n_c) / (2 ^ (n_c + 1) * w_eq ^ n_c * τ ^ (1 - n_c)) := by rfl

/-- The intermediate-buffer coupling strength $K_i$ is strictly positive whenever
$i(\mathsf{w}^*) + d(\mathsf{w}^*) > 0$, $\widetilde{C} > 0$, $\tau > 0$, and
$\mathsf{w}^* > 0$. -/
theorem couplingStrengthInter_pos {inc_eq dec_eq cTilde n_c τ w_eq : ℝ}
    (hinc : 0 < inc_eq + dec_eq) (hc : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w_eq) :
    0 < couplingStrengthInter inc_eq dec_eq cTilde n_c τ w_eq := by
  rw [couplingStrengthInter_def]
  refine div_pos (mul_pos hinc (Real.rpow_pos_of_pos hc n_c)) ?_
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos (n_c + 1)) (Real.rpow_pos_of_pos hw n_c))
    (Real.rpow_pos_of_pos hτ (1 - n_c))

/-- For smooth core traffic ($n_c = 1$), the intermediate-buffer coupling strength is independent
of the round-trip delay $\tau$ and simplifies to
$K_i = \frac{i(\mathsf{w}^*) + d(\mathsf{w}^*)}{\mathsf{w}^*} \cdot \frac{\widetilde{C}}{4}$. -/
@[simp]
theorem couplingStrengthInter_one (inc_eq dec_eq cTilde τ w_eq : ℝ) :
    couplingStrengthInter inc_eq dec_eq cTilde 1 τ w_eq =
      ((inc_eq + dec_eq) / w_eq) * (cTilde / 4) := by
  rw [couplingStrengthInter_def, sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) + 1) = 4 := by norm_num
  rw [h2]
  ring

/-- Right-hand side of the intermediate-buffer coupled phase-oscillator model for equally coupled
TCP flows:
$$\dot{\theta}_m(t) = \omega_m - K_i \sum_{j=1}^2 \sin(\theta_j(t - \tau_j) - \theta_m(t)).$$ -/
def interEquallyCoupledRHS
    (ω τ : Fin 2 → ℝ) (K_i : ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  ω m - K_i * ∑ j : Fin 2, Real.sin (θ j (t - τ j) - θ m t)

/-- Definitional unfolding of `interEquallyCoupledRHS`. -/
theorem interEquallyCoupledRHS_def
    (ω τ : Fin 2 → ℝ) (K_i : ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    interEquallyCoupledRHS ω τ K_i θ m t =
      ω m - K_i * ∑ j : Fin 2, Real.sin (θ j (t - τ j) - θ m t) := by rfl

/-- When the two sets of TCP flows have symmetric parameters ($\tau_m = \tau_0$,
$\mathsf{w}_m^* = w_0$, $r_m = r_0$, $i(\mathsf{w}_m^*) = i_0$, $d(\mathsf{w}_m^*) = d_0$), the
general intermediate-buffer coupled phase-oscillator model reduces to `interEquallyCoupledRHS`
with coupling strength
$K_i = \mathrm{couplingStrengthInter}(i_0, d_0, \widetilde{C}, n_c, \tau_0, w_0)$. -/
theorem interCoupledPhaseRHS_eq_interEquallyCoupledRHS
    (ω : Fin 2 → ℝ) {τ₀ r₀ w₀ : ℝ} (inc₀ dec₀ cTilde n_c : ℝ)
    (hτ : 0 < τ₀) (hw : 0 < w₀) (hr : r₀ ≠ 0)
    (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    interCoupledPhaseRHS ω (fun _ ↦ τ₀) (fun _ ↦ r₀) (fun _ ↦ w₀)
      (fun _ ↦ inc₀) (fun _ ↦ dec₀) cTilde n_c θ m t =
    interEquallyCoupledRHS ω (fun _ ↦ τ₀)
      (couplingStrengthInter inc₀ dec₀ cTilde n_c τ₀ w₀) θ m t := by
  rw [interCoupledPhaseRHS_def, interEquallyCoupledRHS_def, couplingStrengthInter_def]
  have hwτ_pos : 0 < w₀ / τ₀ := div_pos hw hτ
  have hsum_w : (∑ _i : Fin 2, w₀ / τ₀) ^ (n_c + 1) =
      2 ^ (n_c + 1) * (w₀ ^ (n_c + 1) / τ₀ ^ (n_c + 1)) := by
    rw [Fin.sum_univ_two, ← two_mul, Real.mul_rpow two_pos.le hwτ_pos.le,
      Real.div_rpow hw.le hτ.le]
  have hsum_sin :
      (∑ i : Fin 2, (r₀ * Real.sin (θ i (t - τ₀) - θ m t)) / (τ₀ * r₀)) =
        (∑ i : Fin 2, Real.sin (θ i (t - τ₀) - θ m t)) / τ₀ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm τ₀ r₀, mul_div_mul_left _ _ hr]
  have hw_pow : w₀ ^ (n_c + 1) = w₀ ^ n_c * w₀ := by
    rw [Real.rpow_add hw, Real.rpow_one]
  have hτ_pow : τ₀ ^ (n_c + 1) * τ₀ ^ (1 - n_c) = τ₀ ^ (2 : ℝ) := by
    rw [← Real.rpow_add hτ]
    ring_nf
  have hτ_sq : τ₀ ^ (2 : ℝ) = τ₀ * τ₀ := by
    norm_cast
    exact sq τ₀
  have hτ_ne : τ₀ ^ (n_c + 1) ≠ 0 := (Real.rpow_pos_of_pos hτ (n_c + 1)).ne'
  have hτ_1_sub : τ₀ ^ (1 - n_c) = (τ₀ * τ₀) / τ₀ ^ (n_c + 1) := by
    rw [eq_div_iff hτ_ne, mul_comm, hτ_pow, hτ_sq]
  rw [hsum_w, hsum_sin, hw_pow, hτ_1_sub]
  have hw_ne : w₀ ≠ 0 := hw.ne'
  have hτ0_ne : τ₀ ≠ 0 := hτ.ne'
  have h2_ne : (2 : ℝ) ^ (n_c + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos (n_c + 1)).ne'
  have hw_pow_ne : w₀ ^ n_c ≠ 0 := (Real.rpow_pos_of_pos hw n_c).ne'
  field_simp

end Papers.arxiv_2303_10220
