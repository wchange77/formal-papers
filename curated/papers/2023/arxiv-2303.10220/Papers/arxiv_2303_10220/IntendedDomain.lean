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

public import Papers.arxiv_2303_10220.Synchronisation
public import Papers.arxiv_2303_10220.ProtocolSynchronisation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Intended-Domain Non-Vacuity Witnesses

Joint intended-domain non-vacuity witnesses connecting the transport-protocol definitions
(`Protocols`), uncoupled fluid equilibria and intrinsic frequencies (`UncoupledFluid`), coupled
fluid packet-loss and coupling-strength formulas (`CoupledFluid`), protocol-specific coupling
formulas (`ProtocolSynchronisation`), and delayed phase-oscillator synchronisation and spectral
stability results (`Synchronisation`) for Nizar Malangadan, Gaurav Raina, and Debayani Ghosh,
*Synchronisation in TCP networks with Drop-Tail Queues* (`arXiv:2303.10220v1`,
`template.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- `exists_intended_domain_small_buffer_synchronisation`: joint intended-domain witness for
  small-buffer synchronisation with default Compound TCP parameters
  ($\alpha = 0.125$, $\beta = 0.5$, $k = 0.75$), buffer sizes $b = 33$, $B = 66$ ($2b \le B$), and
  non-degenerate phase offset $\phi_0 = \pi / 2 \in (0, \pi)$, satisfying Eqs. (29)--(31), genuine
  in-phase spectral stability `IsSmallInPhaseSpectrallyStable`, the exact DDE trajectory of
  `smallEquallyCoupledRHS`, and positive Kuramoto phase coherence $r(t) = \cos(\phi_0/2) \in (0,1)$.
- `exists_intended_domain_inter_buffer_synchronisation`: joint intended-domain witness for
  intermediate-buffer synchronisation with default Compound TCP parameters and $\phi_0 = \pi / 2$,
  satisfying Eqs. (34)--(36), genuine Earl--Strogatz in-phase spectral stability
  `IsInterInPhaseSpectrallyStable`, the exact DDE trajectory of `interEquallyCoupledRHS`, and
  positive Kuramoto phase coherence $r(t) = \cos(\phi_0/2) \in (0, 1)$.
- `exists_intended_domain_small_buffer_inPhase_synchronisation`: joint in-phase ($\phi_0 = 0$,
  $\omega_1 = \omega_2 = \Omega = \pi / \tau$) intended-domain witness for small-buffer
  synchronisation with exact Kuramoto order parameter $r(t) = 1$ and genuine spectral stability
  `IsSmallSyncSpectrallyStable` at the exact synchronised trajectory.
- `exists_intended_domain_inter_buffer_inPhase_synchronisation`: joint in-phase ($\phi_0 = 0$,
  $\omega_1 = \omega_2$) intended-domain witness for intermediate-buffer synchronisation with exact
  Kuramoto order parameter $r(t) = 1$ and genuine spectral stability `IsInterSyncSpectrallyStable`
  at the exact synchronised trajectory.

## Source correspondence

End-to-end joint satisfiability of Section 2 (Table 1), Section 3 (Tables 2--3), Section 4,
Section 5.1 (Theorem 5.1.1, Table 4, Eqs. (29)--(31)), and Section 5.2 (Theorem 5.2.1, Table 4,
Eqs. (34)--(36)) of `template.tex`.
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

open PaperLib

/-! ### Private Equilibrium, Coupling, and Order-Parameter Helpers -/

private lemma compoundDefault_windowInc_one :
    compoundWindowInc compoundDefaultAlpha compoundDefaultK 1 = 1 / 8 := by
  rw [compoundWindowInc_def, compoundDefaultAlpha_def, compoundDefaultK_def, Real.one_rpow]
  norm_num

private lemma compoundDefault_windowDec_one :
    compoundWindowDec compoundDefaultBeta 1 = 1 / 2 := by
  rw [compoundWindowDec_def, compoundDefaultBeta_def]
  norm_num

private lemma edgeLossSmallSmooth_five_rpow {b : ℝ} (hb : b ≠ 0) :
    edgeLossSmallSmooth (5 ^ (1 / b)) 1 b 1 = 1 / 5 := by
  rw [edgeLossSmallSmooth_def, mul_one, one_div,
    Real.inv_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _).le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5), one_div_mul_cancel hb, Real.rpow_one]
  norm_num

private lemma kuramotoOrderParam_pi_div_two (Ω t : ℝ) :
    Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω (Real.pi / 2) m t) =
        Real.cos (Real.pi / 2 / 2) ∧
      Real.cos (Real.pi / 2 / 2) ∈ Set.Ioo 0 1 := by
  have hπ := Real.pi_pos
  refine ⟨kuramotoOrderParam_syncPhaseTrajectory ⟨by linarith, by linarith⟩ t, ?_⟩
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  refine ⟨div_pos (Real.sqrt_pos.mpr two_pos) two_pos, ?_⟩
  rw [div_lt_one two_pos, ← Real.sqrt_sq zero_lt_two.le]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private def interWitnessC' : ℝ :=
  11 * compoundWindowDec compoundDefaultBeta 11 /
    (compoundWindowInc compoundDefaultAlpha compoundDefaultK 11 +
      compoundWindowDec compoundDefaultBeta 11)

private def interWitnessOmega1 : ℝ :=
  intrinsicFreqInter
    (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
    (compoundWindowDec compoundDefaultBeta) interWitnessC' 1 1 11

private lemma interWitness_props :
    0 < interWitnessC' ∧ interWitnessC' * 1 < 11 ∧
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossInterSmooth interWitnessC' 1) 11 ∧
      33 / 8 < interWitnessOmega1 ∧ interWitnessOmega1 ≤ 11 / 2 := by
  set inc11 : ℝ := compoundWindowInc compoundDefaultAlpha compoundDefaultK 11
  set dec11 : ℝ := compoundWindowDec compoundDefaultBeta 11
  have hinc11_pos : 0 < inc11 := by
    rw [show inc11 = compoundWindowInc compoundDefaultAlpha compoundDefaultK 11 from rfl,
      compoundWindowInc_def]
    exact mul_pos compoundDefaultAlpha_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hinc11_lt : inc11 < 1 / 8 := by
    rw [show inc11 = compoundWindowInc compoundDefaultAlpha compoundDefaultK 11 from rfl,
      compoundWindowInc_def, compoundDefaultAlpha_def, compoundDefaultK_def]
    have hpow : (11 : ℝ) ^ ((0.75 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hdec11_val : dec11 = 11 / 2 := by
    rw [show dec11 = compoundWindowDec compoundDefaultBeta 11 from rfl,
      compoundWindowDec_def, compoundDefaultBeta_def]
    norm_num
  have hdec11_pos : 0 < dec11 := by linarith
  have hsum_pos : 0 < inc11 + dec11 := add_pos hinc11_pos hdec11_pos
  have hc'_eq : interWitnessC' = 11 * dec11 / (inc11 + dec11) := rfl
  have hc'_pos : 0 < interWitnessC' := by
    rw [hc'_eq]; exact div_pos (mul_pos (by norm_num) hdec11_pos) hsum_pos
  have hct_lt : interWitnessC' * 1 < 11 := by
    rw [hc'_eq, mul_one, div_lt_iff₀ hsum_pos]; linarith
  have hpe_val : edgeLossInterSmooth interWitnessC' 1 11 = inc11 / (inc11 + dec11) := by
    rw [edgeLossInterSmooth_of_gt hc'_pos.le zero_le_one hct_lt, hc'_eq]
    have hsum_ne : inc11 + dec11 ≠ 0 := hsum_pos.ne'
    field_simp; ring
  have heq :
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossInterSmooth interWitnessC' 1) 11 := by
    rw [isTcpEquilibrium_iff]
    change inc11 * (1 - edgeLossInterSmooth interWitnessC' 1 11) =
      dec11 * edgeLossInterSmooth interWitnessC' 1 11
    rw [hpe_val]
    have hsum_ne : inc11 + dec11 ≠ 0 := hsum_pos.ne'
    field_simp; ring
  have hpe_nonneg : 0 ≤ edgeLossInterSmooth interWitnessC' 1 11 := by
    rw [hpe_val]; exact div_nonneg hinc11_pos.le hsum_pos.le
  have hpe_lt : edgeLossInterSmooth interWitnessC' 1 11 < 1 / 5 := by
    rw [hpe_val, div_lt_iff₀ hsum_pos]; linarith
  have hω₁_eq :
      interWitnessOmega1 =
        (11 / 2) * Real.sqrt (1 - (25 / 16) * (edgeLossInterSmooth interWitnessC' 1 11) ^ 2) := by
    rw [show interWitnessOmega1 = intrinsicFreqInter
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta) interWitnessC' 1 1 11 from rfl,
      intrinsicFreqInter_compound_smooth compoundDefaultAlpha_pos compoundDefaultBeta_pos
        hc'_pos.le zero_lt_one hct_lt heq,
      compoundIntrinsicFreqInterSmooth_def, compoundDefaultBeta_def, compoundDefaultK_def]
    norm_num
  have hrad_gt :
      (3 / 4 : ℝ) ^ 2 < 1 - (25 / 16) * (edgeLossInterSmooth interWitnessC' 1 11) ^ 2 := by
    have hsq_lt : (edgeLossInterSmooth interWitnessC' 1 11) ^ 2 < (1 / 5 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hpe_nonneg, abs_of_pos (by norm_num)]; exact hpe_lt)
    linarith
  have hrad_le : 1 - (25 / 16) * (edgeLossInterSmooth interWitnessC' 1 11) ^ 2 ≤ 1 ^ 2 := by
    have hsq_nonneg : 0 ≤ (edgeLossInterSmooth interWitnessC' 1 11) ^ 2 := sq_nonneg _
    linarith
  have hsqrt_gt :
      (3 / 4 : ℝ) < Real.sqrt (1 - (25 / 16) * (edgeLossInterSmooth interWitnessC' 1 11) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt
  have hsqrt_le :
      Real.sqrt (1 - (25 / 16) * (edgeLossInterSmooth interWitnessC' 1 11) ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hrad_le
  exact ⟨hc'_pos, hct_lt, heq, by linarith, by linarith⟩

private lemma exists_cTilde_inter_eleven {K_i : ℝ} (hK : 0 < K_i) :
    ∃ cTilde : ℝ, 0 < cTilde ∧
      K_i = compoundCouplingStrengthInterSmooth
        compoundDefaultAlpha compoundDefaultBeta compoundDefaultK cTilde 11 := by
  let coeff : ℝ := compoundDefaultAlpha * (11 : ℝ) ^ (compoundDefaultK - 2) + compoundDefaultBeta
  have hcoeff_pos : 0 < coeff :=
    add_pos (mul_pos compoundDefaultAlpha_pos (Real.rpow_pos_of_pos (by norm_num) _))
      compoundDefaultBeta_pos
  refine ⟨4 * K_i / coeff, div_pos (mul_pos (by norm_num) hK) hcoeff_pos, ?_⟩
  rw [compoundCouplingStrengthInterSmooth_def]
  change K_i = coeff * (4 * K_i / coeff / 4)
  have hcoeff_ne : coeff ≠ 0 := hcoeff_pos.ne'
  field_simp

/-! ### Phase-Offset Intended-Domain Witnesses -/

/-- Joint intended-domain non-vacuity witness for small-buffer synchronisation with default
Compound TCP parameters ($\alpha = 0.125$, $\beta = 0.5$, $k = 0.75$): there exist positive
network and oscillator parameters with $2 b \le B$ and $\phi_0 \in (0, \pi)$ such that
$\mathsf{w}^*$ is an uncoupled small-buffer fluid equilibrium, $\omega_1$ is the small-buffer
intrinsic frequency at $\mathsf{w}^*$, $K_s$ is the exact small-buffer coupling strength at
$\mathsf{w}^*$, and $(\Omega, \phi_0)$ simultaneously satisfies the phase-locking balance,
collective frequency equation, scalar stability inequality, genuine in-phase spectral stability
`IsSmallInPhaseSpectrallyStable`, the exact delayed differential equation trajectory of
`smallEquallyCoupledRHS`, and positive Kuramoto phase coherence
$r(t) = \cos(\phi_0 / 2) \in (0, 1)$. -/
theorem exists_intended_domain_small_buffer_synchronisation :
    ∃ (c' cTilde τ b B w_eq ω₁ ω₂ K_s Ω ϕ₀ : ℝ),
      0 < c' ∧ 0 < cTilde ∧ 0 < τ ∧ 0 < b ∧ 0 < B ∧ 2 * b ≤ B ∧ 0 < w_eq ∧
      0 < ω₁ ∧ 0 < ω₂ ∧ 0 < K_s ∧ 0 < Ω ∧ ϕ₀ ∈ Set.Ioo 0 Real.pi ∧
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossSmallSmooth c' τ b) w_eq ∧
      K_s = couplingStrengthSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK w_eq) τ
        (edgeLossSmallSmooth c' τ b w_eq)
        (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) ∧
      ω₁ = intrinsicFreqSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta) τ b 1 w_eq ∧
      K_s * (B / 1) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ ∧
      Ω = ω₁ + K_s * (B / (2 * 1) - b / 1) * Real.sin (Ω * τ) +
        (K_s * B / (2 * 1)) * Real.sin (Ω * τ + ϕ₀) ∧
      K_s * (B / 1 - b / 1) * Real.cos (Ω * τ) < 0 ∧
      IsSmallInPhaseSpectrallyStable K_s B 1 b 1 Ω τ ∧
      (∀ (m : Fin 2) (t : ℝ),
        HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
          (smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B 1 b 1 K_s
            (syncPhaseTrajectory Ω ϕ₀) m t) t) ∧
      (∀ t : ℝ,
        Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω ϕ₀ m t) =
            Real.cos (ϕ₀ / 2) ∧
          Real.cos (ϕ₀ / 2) ∈ Set.Ioo 0 1) := by
  let c' : ℝ := 5 ^ (1 / (33 : ℝ))
  let τ : ℝ := 1
  let b : ℝ := 33
  let B : ℝ := 66
  let w_eq : ℝ := 1
  let ω₁ : ℝ := intrinsicFreqSmall
    (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
    (compoundWindowDec compoundDefaultBeta) τ b 1 w_eq
  let Ω : ℝ := Real.pi
  let ϕ₀ : ℝ := Real.pi / 2
  let K_s : ℝ := (ω₁ - Ω) / 33
  let ω₂ : ℝ := ω₁ - 66 * K_s
  let p_core : ℝ := (1 / 5) / ((1 / 8) / K_s - 1)
  let cTilde : ℝ := 2 / p_core ^ (1 / (66 : ℝ))
  have hc'_pos : 0 < c' := Real.rpow_pos_of_pos (by norm_num) _
  have hpe : edgeLossSmallSmooth c' τ b w_eq = 1 / 5 :=
    edgeLossSmallSmooth_five_rpow (by norm_num : (33 : ℝ) ≠ 0)
  have heq :
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossSmallSmooth c' τ b) w_eq := by
    rw [isTcpEquilibrium_iff, compoundDefault_windowInc_one, compoundDefault_windowDec_one, hpe]
    norm_num
  have hω₁_val : ω₁ = Real.sqrt 1088 / 8 := by
    dsimp only [ω₁]
    rw [intrinsicFreqSmall_compound_smooth compoundDefaultAlpha_pos compoundDefaultBeta_pos
      zero_lt_one heq, compoundIntrinsicFreqSmallSmooth_def,
      compoundDefaultAlpha_def, compoundDefaultK_def]
    dsimp only [τ, b, w_eq]
    rw [hpe, Real.one_rpow]
    norm_num; ring
  have hsqrt_gt : 32 < Real.sqrt 1088 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 1088 < 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hπ_gt : 3 < Real.pi := Real.pi_gt_three
  have hπ_lt : Real.pi < 4 := Real.pi_lt_four
  have hω₁_gt : 4 < ω₁ := by linarith
  have hω₁_lt : ω₁ < 33 / 8 := by linarith
  have hK_pos : 0 < K_s := by dsimp only [K_s, Ω]; linarith
  have hK_lt : K_s < 1 / 8 := by dsimp only [K_s, Ω]; linarith
  have hω₂_pos : 0 < ω₂ := by dsimp only [ω₂, K_s, Ω]; linarith
  have hpcore_pos : 0 < p_core :=
    div_pos (by norm_num) (sub_pos.mpr ((one_lt_div hK_pos).mpr hK_lt))
  have hcTilde_pos : 0 < cTilde := div_pos two_pos (Real.rpow_pos_of_pos hpcore_pos _)
  have hpcore_eq : coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq = p_core := by
    rw [coreLossSmallBursty_def]
    dsimp only [cTilde, B, τ, w_eq]
    have h1 : (1 + 1) / (2 / p_core ^ (1 / (66 : ℝ))) = p_core ^ (1 / (66 : ℝ)) := by
      have hp_ne : p_core ^ (1 / (66 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpcore_pos _).ne'
      field_simp; ring
    rw [div_one, one_mul, h1, ← Real.rpow_mul hpcore_pos.le]
    norm_num
  have hK_eq :
      K_s = couplingStrengthSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK w_eq) τ
        (edgeLossSmallSmooth c' τ b w_eq)
        (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) := by
    rw [couplingStrengthSmall_def, compoundDefault_windowInc_one, hpe, hpcore_eq]
    dsimp only [τ, p_core]
    have hden_ne : (1 / 8) / K_s - 1 ≠ 0 :=
      (sub_pos.mpr ((one_lt_div hK_pos).mpr hK_lt)).ne'
    have hK_ne : K_s ≠ 0 := hK_pos.ne'
    field_simp; ring
  have hsin_Ωτ : Real.sin (Ω * τ) = 0 := by dsimp only [Ω, τ]; rw [mul_one, Real.sin_pi]
  have hcos_Ωτ : Real.cos (Ω * τ) = -1 := by dsimp only [Ω, τ]; rw [mul_one, Real.cos_pi]
  have hsin_add : Real.sin (Ω * τ + ϕ₀) = -1 := by
    dsimp only [Ω, τ, ϕ₀]; rw [mul_one, Real.sin_add_pi_div_two, Real.cos_pi]
  have hrel1 : K_s * (B / 1) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ := by
    rw [show Real.sin ϕ₀ = 1 from Real.sin_pi_div_two, hcos_Ωτ]; dsimp only [B, ω₂]; ring
  have hrel2 :
      Ω = ω₁ + K_s * (B / (2 * 1) - b / 1) * Real.sin (Ω * τ) +
        (K_s * B / (2 * 1)) * Real.sin (Ω * τ + ϕ₀) := by
    rw [hsin_Ωτ, hsin_add]; dsimp only [B, b, K_s]; ring
  have hscalar : K_s * (B / 1 - b / 1) * Real.cos (Ω * τ) < 0 := by
    rw [hcos_Ωτ]; dsimp only [B, b]; linarith
  have hstab : IsSmallInPhaseSpectrallyStable K_s B 1 b 1 Ω τ :=
    isSmallInPhaseSpectrallyStable_of_two_mul_le zero_lt_one
      (by rw [hcos_Ωτ]; linarith) (by dsimp only [B]; norm_num)
      (by dsimp only [b]; norm_num) (by dsimp only [B, b]; norm_num)
  exact ⟨c', cTilde, τ, b, B, w_eq, ω₁, ω₂, K_s, Ω, ϕ₀,
    hc'_pos, hcTilde_pos, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    by linarith, hω₂_pos, hK_pos, Real.pi_pos,
    ⟨div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩,
    heq, hK_eq, rfl, hrel1, hrel2, hscalar, hstab,
    fun m t ↦ thm1_small_buffer_synchronisation hrel1 hrel2 m t,
    fun t ↦ kuramotoOrderParam_pi_div_two Ω t⟩

/-- Joint intended-domain non-vacuity witness for intermediate-buffer synchronisation with default
Compound TCP parameters ($\alpha = 0.125$, $\beta = 0.5$, $k = 0.75$): there exist positive
network and oscillator parameters with $c' \tau < \mathsf{w}^*$ and $\phi_0 \in (0, \pi)$ such that
$\mathsf{w}^*$ is an uncoupled intermediate-buffer fluid equilibrium, $\omega_1$ is the
intermediate-buffer intrinsic frequency at $\mathsf{w}^*$, $K_i$ is the exact intermediate-buffer
coupling strength at $\mathsf{w}^*$, and $(\Omega, \phi_0)$ simultaneously satisfies the
phase-locking balance, collective frequency equation, scalar stability inequality, genuine
Earl--Strogatz in-phase spectral stability `IsInterInPhaseSpectrallyStable`, the exact delayed
differential equation trajectory of `interEquallyCoupledRHS`, and positive Kuramoto phase
coherence $r(t) = \cos(\phi_0 / 2) \in (0, 1)$. -/
theorem exists_intended_domain_inter_buffer_synchronisation :
    ∃ (c' cTilde τ w_eq ω₁ ω₂ K_i Ω ϕ₀ : ℝ),
      0 < c' ∧ 0 < cTilde ∧ 0 < τ ∧ 0 < w_eq ∧ c' * τ < w_eq ∧
      0 < ω₁ ∧ 0 < ω₂ ∧ 0 < K_i ∧ 0 < Ω ∧ ϕ₀ ∈ Set.Ioo 0 Real.pi ∧
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossInterSmooth c' τ) w_eq ∧
      K_i = compoundCouplingStrengthInterSmooth
        compoundDefaultAlpha compoundDefaultBeta compoundDefaultK cTilde w_eq ∧
      ω₁ = intrinsicFreqInter
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta) c' τ 1 w_eq ∧
      2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ ∧
      Ω = ω₁ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + ϕ₀) ∧
      2 * K_i * Real.cos (Ω * τ) < 0 ∧
      IsInterInPhaseSpectrallyStable K_i Ω τ ∧
      (∀ (m : Fin 2) (t : ℝ),
        HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
          (interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
            (syncPhaseTrajectory Ω ϕ₀) m t) t) ∧
      (∀ t : ℝ,
        Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω ϕ₀ m t) =
            Real.cos (ϕ₀ / 2) ∧
          Real.cos (ϕ₀ / 2) ∈ Set.Ioo 0 1) := by
  let Ω : ℝ := Real.pi
  let ϕ₀ : ℝ := Real.pi / 2
  let K_i : ℝ := interWitnessOmega1 - Ω
  let ω₂ : ℝ := interWitnessOmega1 - 2 * K_i
  obtain ⟨hc'_pos, hct_lt, heq, hω₁_gt, hω₁_le⟩ := interWitness_props
  have hπ_gt : 3 < Real.pi := Real.pi_gt_three
  have hπ_lt : Real.pi < 4 := Real.pi_lt_four
  have hK_pos : 0 < K_i := by dsimp only [K_i, Ω]; linarith
  have hω₂_pos : 0 < ω₂ := by dsimp only [ω₂, K_i, Ω]; linarith
  obtain ⟨cTilde, hcTilde_pos, hK_eq⟩ := exists_cTilde_inter_eleven hK_pos
  have hsin_Ωτ : Real.sin (Ω * 1) = 0 := by dsimp only [Ω]; rw [mul_one, Real.sin_pi]
  have hcos_Ωτ : Real.cos (Ω * 1) = -1 := by dsimp only [Ω]; rw [mul_one, Real.cos_pi]
  have hsin_add : Real.sin (Ω * 1 + ϕ₀) = -1 := by
    dsimp only [Ω, ϕ₀]; rw [mul_one, Real.sin_add_pi_div_two, Real.cos_pi]
  have hrel1 : 2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * 1) = ω₂ - interWitnessOmega1 := by
    rw [show Real.sin ϕ₀ = 1 from Real.sin_pi_div_two, hcos_Ωτ]; dsimp only [ω₂]; ring
  have hrel2 : Ω = interWitnessOmega1 + K_i * Real.sin (Ω * 1) + K_i * Real.sin (Ω * 1 + ϕ₀) := by
    rw [hsin_Ωτ, hsin_add]; dsimp only [K_i]; ring
  have hscalar : 2 * K_i * Real.cos (Ω * 1) < 0 := by rw [hcos_Ωτ]; linarith
  have hstab : IsInterInPhaseSpectrallyStable K_i Ω 1 :=
    (isInterInPhaseSpectrallyStable_iff zero_lt_one).mpr hscalar
  exact ⟨interWitnessC', cTilde, 1, 11, interWitnessOmega1, ω₂, K_i, Ω, ϕ₀,
    hc'_pos, hcTilde_pos, zero_lt_one, by norm_num, hct_lt,
    by linarith, hω₂_pos, hK_pos, Real.pi_pos,
    ⟨div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩,
    heq, hK_eq, rfl, hrel1, hrel2, hscalar, hstab,
    fun m t ↦ thm2_inter_buffer_synchronisation hrel1 hrel2 m t,
    fun t ↦ kuramotoOrderParam_pi_div_two Ω t⟩

/-! ### In-Phase Intended-Domain Witnesses -/

/-- Joint in-phase ($\phi_0 = 0$) intended-domain non-vacuity witness for small-buffer
synchronisation with default Compound TCP parameters: there exist positive network and oscillator
parameters with $2 b \le B$ and $\omega_1 = \Omega = \pi / \tau$ such that $\mathsf{w}^*$ is an
uncoupled small-buffer fluid equilibrium, $K_s$ is the exact small-buffer coupling strength,
$\omega_1$ is the intrinsic frequency, the exact in-phase trajectory `syncPhaseTrajectory Ω 0`
solves `smallEquallyCoupledRHS`, has unit Kuramoto order parameter $r(t) = 1$, and is genuinely
spectrally stable (`IsSmallSyncSpectrallyStable`) at that exact trajectory. -/
theorem exists_intended_domain_small_buffer_inPhase_synchronisation :
    ∃ (c' cTilde τ b B w_eq ω₁ K_s Ω : ℝ),
      0 < c' ∧ 0 < cTilde ∧ 0 < τ ∧ 0 < b ∧ 0 < B ∧ 2 * b ≤ B ∧ 0 < w_eq ∧
      0 < ω₁ ∧ 0 < K_s ∧ 0 < Ω ∧ Ω = Real.pi / τ ∧ ω₁ = Ω ∧
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossSmallSmooth c' τ b) w_eq ∧
      K_s = couplingStrengthSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK w_eq) τ
        (edgeLossSmallSmooth c' τ b w_eq)
        (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) ∧
      ω₁ = intrinsicFreqSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta) τ b 1 w_eq ∧
      Ω = ω₁ + K_s * (B / 1 - b / 1) * Real.sin (Ω * τ) ∧
      K_s * (B / 1 - b / 1) * Real.cos (Ω * τ) < 0 ∧
      IsSmallSyncSpectrallyStable K_s B 1 b 1 Ω τ 0 ∧
      (∀ (m : Fin 2) (t : ℝ),
        HasDerivAt (syncPhaseTrajectory Ω 0 m)
          (smallEquallyCoupledRHS (fun _ ↦ ω₁) (fun _ ↦ τ) B 1 b 1 K_s
            (syncPhaseTrajectory Ω 0) m t) t) ∧
      (∀ t : ℝ,
        Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω 0 m t) = 1) := by
  let b : ℝ := Real.sqrt (64 * Real.pi ^ 2 + 1)
  let B : ℝ := 2 * b
  let c' : ℝ := 5 ^ (1 / b)
  let cTilde : ℝ := 2 * 5 ^ (1 / B)
  let ω₁ : ℝ := intrinsicFreqSmall
    (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
    (compoundWindowDec compoundDefaultBeta) 1 b 1 1
  let K_s : ℝ := 1 / 16
  let Ω : ℝ := Real.pi
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := mul_pos two_pos hb_pos
  have hc'_pos : 0 < c' := Real.rpow_pos_of_pos (by norm_num) _
  have hcTilde_pos : 0 < cTilde := mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hpe : edgeLossSmallSmooth c' 1 b 1 = 1 / 5 := edgeLossSmallSmooth_five_rpow hb_pos.ne'
  have heq :
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossSmallSmooth c' 1 b) 1 := by
    rw [isTcpEquilibrium_iff, compoundDefault_windowInc_one, compoundDefault_windowDec_one, hpe]
    norm_num
  have hb_sq : b ^ 2 = 64 * Real.pi ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hω₁_eq_pi : ω₁ = Real.pi := by
    dsimp only [ω₁]
    rw [intrinsicFreqSmall_compound_smooth compoundDefaultAlpha_pos compoundDefaultBeta_pos
      zero_lt_one heq, compoundIntrinsicFreqSmallSmooth_def,
      compoundDefaultAlpha_def, compoundDefaultK_def, hpe, Real.one_rpow]
    have hrad : b ^ 2 - (0.75 - 2) ^ 2 * (1 - 1 / 5 : ℝ) ^ 2 = (8 * Real.pi) ^ 2 := by
      rw [hb_sq]; ring
    rw [hrad, Real.sqrt_sq (by positivity)]; ring
  have hpcore : coreLossSmallBursty cTilde B 1 1 1 1 1 = 1 / 5 := by
    rw [coreLossSmallBursty_def]
    dsimp only [cTilde]
    have hbase : ((1 : ℝ) / 1 + 1 / 1) / (2 * (5 : ℝ) ^ (1 / B)) = ((5 : ℝ) ^ (1 / B))⁻¹ := by
      have h5 : (5 : ℝ) ^ (1 / B) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp; ring
    rw [hbase, div_one, one_mul, div_one,
      Real.inv_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _).le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5), one_div_mul_cancel hB_pos.ne', Real.rpow_one]
    norm_num
  have hK_eq :
      K_s = couplingStrengthSmall
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK 1) 1
        (edgeLossSmallSmooth c' 1 b 1)
        (coreLossSmallBursty cTilde B 1 1 1 1 1) := by
    rw [couplingStrengthSmall_def, compoundDefault_windowInc_one, hpe, hpcore]
    dsimp only [K_s]; norm_num
  have hsin_Ωτ : Real.sin (Ω * 1) = 0 := by dsimp only [Ω]; rw [mul_one, Real.sin_pi]
  have hcos_Ωτ : Real.cos (Ω * 1) = -1 := by dsimp only [Ω]; rw [mul_one, Real.cos_pi]
  have hΩ_eq : Ω = ω₁ + K_s * (B / 1 - b / 1) * Real.sin (Ω * 1) := by
    rw [hsin_Ωτ, mul_zero, add_zero, hω₁_eq_pi]
  have hscalar : K_s * (B / 1 - b / 1) * Real.cos (Ω * 1) < 0 := by
    rw [hcos_Ωτ]; dsimp only [K_s, B]; linarith
  have hstab : IsSmallSyncSpectrallyStable K_s B 1 b 1 Ω 1 0 := by
    rw [isSmallSyncSpectrallyStable_zero_iff]
    exact isSmallInPhaseSpectrallyStable_of_two_mul_le zero_lt_one
      (by rw [hcos_Ωτ]; dsimp only [K_s]; norm_num)
      (by rw [div_one]; exact hB_pos) (by rw [div_one]; exact hb_pos.le) (by simp [B])
  refine ⟨c', cTilde, 1, b, B, 1, ω₁, K_s, Ω,
    hc'_pos, hcTilde_pos, zero_lt_one, hb_pos, hB_pos, le_rfl, zero_lt_one,
    by rw [hω₁_eq_pi]; exact Real.pi_pos, by dsimp only [K_s]; norm_num, Real.pi_pos,
    by dsimp only [Ω]; rw [div_one], hω₁_eq_pi,
    heq, hK_eq, rfl, hΩ_eq, hscalar, hstab,
    fun m t ↦ thm1_small_buffer_synchronisation_equal_freq hΩ_eq m t, fun t ↦ ?_⟩
  rw [kuramotoOrderParam_syncPhaseTrajectory_abs, zero_div, Real.cos_zero, abs_one]

/-- Joint in-phase ($\phi_0 = 0$) intended-domain non-vacuity witness for intermediate-buffer
synchronisation with default Compound TCP parameters: there exist positive network and oscillator
parameters with $c' \tau < \mathsf{w}^*$ such that $\mathsf{w}^*$ is an uncoupled
intermediate-buffer fluid equilibrium, $K_i$ is the exact intermediate-buffer coupling strength,
$\omega_1$ is the intrinsic frequency, the exact in-phase trajectory `syncPhaseTrajectory Ω 0`
solves `interEquallyCoupledRHS`, has unit Kuramoto order parameter $r(t) = 1$, and is genuinely
spectrally stable (`IsInterSyncSpectrallyStable`) at that exact trajectory. -/
theorem exists_intended_domain_inter_buffer_inPhase_synchronisation :
    ∃ (c' cTilde τ w_eq ω₁ K_i Ω : ℝ),
      0 < c' ∧ 0 < cTilde ∧ 0 < τ ∧ 0 < w_eq ∧ c' * τ < w_eq ∧
      0 < ω₁ ∧ 0 < K_i ∧ 0 < Ω ∧
      IsTcpEquilibrium
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta)
        (edgeLossInterSmooth c' τ) w_eq ∧
      K_i = compoundCouplingStrengthInterSmooth
        compoundDefaultAlpha compoundDefaultBeta compoundDefaultK cTilde w_eq ∧
      ω₁ = intrinsicFreqInter
        (compoundWindowInc compoundDefaultAlpha compoundDefaultK)
        (compoundWindowDec compoundDefaultBeta) c' τ 1 w_eq ∧
      Ω = ω₁ + 2 * K_i * Real.sin (Ω * τ) ∧
      2 * K_i * Real.cos (Ω * τ) < 0 ∧
      IsInterSyncSpectrallyStable K_i Ω τ 0 ∧
      (∀ (m : Fin 2) (t : ℝ),
        HasDerivAt (syncPhaseTrajectory Ω 0 m)
          (interEquallyCoupledRHS (fun _ ↦ ω₁) (fun _ ↦ τ) K_i
            (syncPhaseTrajectory Ω 0) m t) t) ∧
      (∀ t : ℝ,
        Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω 0 m t) = 1) := by
  let Ω : ℝ := 5 * Real.pi / 4
  let K_i : ℝ := (interWitnessOmega1 - Ω) / Real.sqrt 2
  obtain ⟨hc'_pos, hct_lt, heq, hω₁_gt, _⟩ := interWitness_props
  have hπ_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hΩ_lt : Ω < interWitnessOmega1 := by dsimp only [Ω]; linarith
  have hK_pos : 0 < K_i := div_pos (sub_pos.mpr hΩ_lt) hsqrt2_pos
  obtain ⟨cTilde, hcTilde_pos, hK_eq⟩ := exists_cTilde_inter_eleven hK_pos
  have hsin_Ωτ : Real.sin (Ω * 1) = -(Real.sqrt 2 / 2) := by
    dsimp only [Ω]
    rw [mul_one, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four]
  have hcos_Ωτ : Real.cos (Ω * 1) = -(Real.sqrt 2 / 2) := by
    dsimp only [Ω]
    rw [mul_one, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]
  have hΩ_eq : Ω = interWitnessOmega1 + 2 * K_i * Real.sin (Ω * 1) := by
    rw [hsin_Ωτ]; dsimp only [K_i]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
    field_simp; ring
  have hscalar : 2 * K_i * Real.cos (Ω * 1) < 0 := by
    rw [hcos_Ωτ]
    have hprod : 0 < K_i * Real.sqrt 2 := mul_pos hK_pos hsqrt2_pos
    linarith
  have hstab : IsInterSyncSpectrallyStable K_i Ω 1 0 := by
    rw [isInterSyncSpectrallyStable_zero_iff]
    exact (isInterInPhaseSpectrallyStable_iff zero_lt_one).mpr hscalar
  refine ⟨interWitnessC', cTilde, 1, 11, interWitnessOmega1, K_i, Ω,
    hc'_pos, hcTilde_pos, zero_lt_one, by norm_num, hct_lt,
    by linarith, hK_pos, by dsimp only [Ω]; positivity,
    heq, hK_eq, rfl, hΩ_eq, hscalar, hstab,
    fun m t ↦ thm2_inter_buffer_synchronisation_equal_freq hΩ_eq m t, fun t ↦ ?_⟩
  rw [kuramotoOrderParam_syncPhaseTrajectory_abs, zero_div, Real.cos_zero, abs_one]

end Papers.arxiv_2303_10220
