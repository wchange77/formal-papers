# Synchronisation in TCP Networks with Drop-Tail Queues (`arXiv:2303.10220v1`)

Lean 4 formalization of the analytical models, coupled phase-oscillator reductions, spectral delay
stability analysis, and synchronisation theorems from *Synchronisation in TCP networks with
Drop-Tail Queues* by Nizar Malangadan, Gaurav Raina, and Debayani Ghosh (`arXiv:2303.10220v1`).

## Formalization Notes

The following minor algebraic and stability-scope discrepancies were noted while formalizing
`arXiv:2303.10220v1` (`template.tex`). Each item is paired with both
the sharp amended statement and a compiling counterexample on the paper's domain parameters under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Table 4 (`template.tex` line 1014): Omitted $\alpha_{\max}$ in TCP Illinois Intermediate-Buffer Coupling Strength $K_i$

- **Source location**: Section 5.1, Table 4 (`template.tex` line 1014), third row (*Illinois*),
  third column (*Coupling strength: intermediate buffer ($K_i$)*).
- **Statement in source**: Table 4 lists the smooth-traffic ($n_c = 1$) intermediate-buffer
  coupling strength for TCP Illinois as
  $$\left(\frac{1}{(\mathsf{w}^*)^2} + \beta_{\min}\right)\frac{\widetilde{C}}{4}.$$
- **Note**: In Table 1 (`template.tex` line 304), TCP Illinois has window increase and decrease
  functions $i(\mathsf{w}) = \alpha_{\max} / \mathsf{w}$ and $d(\mathsf{w}) = \beta_{\min}\mathsf{w}$
  (with default parameters $\alpha_{\max} = 10$ and $\beta_{\min} = 0.125$). Substituting these into
  the general intermediate-buffer coupling strength (Equation (28), `template.tex` line 976) with
  $n_c = 1$ gives
  $$K_i = \frac{i(\mathsf{w}^*) + d(\mathsf{w}^*)}{4\mathsf{w}^*}\widetilde{C} = \left(\frac{\alpha_{\max}}{(\mathsf{w}^*)^2} + \beta_{\min}\right)\frac{\widetilde{C}}{4}.$$
  The expression printed in Table 4 replaces $\alpha_{\max}$ by $1$ in the numerator (whereas the
  small-buffer column on line 1013 retains $\alpha_{\max}$).
- **Lean formalization and counterexample** (`Papers.arxiv_2303_10220.ProtocolSynchronisation`):
  - Repaired derivation: `Papers.arxiv_2303_10220.couplingStrengthInter_illinois_smooth` proves
    that Equation (28) with $n_c = 1$ evaluates to
    `Papers.arxiv_2303_10220.illinoisCouplingStrengthInterSmooth`.
  - Equivalence condition:
    `Papers.arxiv_2303_10220.illinoisCouplingStrengthInterSmooth_eq_table4_iff` proves agreement
    with `Papers.arxiv_2303_10220.illinoisCouplingStrengthInterTable4` (for $\widetilde{C} \ne 0$,
    $\mathsf{w}^* \ne 0$) if and only if $\alpha_{\max} = 1$.
  - Counterexample on default parameters:
    `Papers.arxiv_2303_10220.illinoisCouplingStrengthInter_default_ne_table4` proves strict
    inequality for default TCP Illinois parameters ($\alpha_{\max} = 10$, $\beta_{\min} = 0.125$)
    and any $\widetilde{C} > 0$, $\tau > 0$, $\mathsf{w}^* > 0$.

### 2. Table 4 (`template.tex` lines 1008, 1010, 1013): Delay Factor $\tau^{B - b}$ in Small-Buffer Coupling Strength $K_s$ When $b \ne B$

- **Source location**: Section 5.1, Table 4 (`template.tex` lines 1008, 1010, 1013), second column
  (*Coupling strength: small buffer ($K_s$)*).
- **Statement in source**: Table 4 lists the denominator of $K_s$ for smooth traffic ($n_e = n_c =
  1$) as
  $$\tau\left(1 + \frac{(\mathsf{w}^*/c)^b}{(2\mathsf{w}^*/\widetilde{C})^B}\right).$$
- **Note**: From Equation (2) (line 324) and Equation (15) (line 723) with $n_e = n_c = 1$,
  $c'_m = c$, $b_m = b$, and $\tau_1 = \tau_2 = \tau$, the equilibrium edge and core packet loss
  probabilities are $p(\mathsf{w}^*) = (\mathsf{w}^* / (c\tau))^b$ and $p_c(\mathsf{w}^*, \mathsf{w}^*) =
  (2\mathsf{w}^* / (\widetilde{C}\tau))^B$. Their ratio in Equation (21) (line 843) is therefore
  $$\frac{p(\mathsf{w}^*)}{p_c(\mathsf{w}^*, \mathsf{w}^*)} = \frac{(\mathsf{w}^*/(c\tau))^b}{(2\mathsf{w}^*/(\widetilde{C}\tau))^B} = \tau^{B - b}\frac{(\mathsf{w}^*/c)^b}{(2\mathsf{w}^*/\widetilde{C})^B}.$$
  Cancelling $\tau$ between numerator and denominator is valid whenever $b = B$ (as in the
  small-buffer simulation scenarios of Section 6, line 1485) or $\tau = 1$, but omits the factor
  $\tau^{B - b}$ when $b \ne B$ and $\tau \ne 1$.
- **Lean formalization and counterexample** (`Papers.arxiv_2303_10220.ProtocolSynchronisation`):
  - General ratio identity: `Papers.arxiv_2303_10220.edgeLossSmallSmooth_div_coreLossSmallBursty_one`.
  - Equal-buffer / unit-delay specialization:
    `Papers.arxiv_2303_10220.couplingStrengthSmall_compound_eq_table4_of_eq_buffer`,
    `Papers.arxiv_2303_10220.couplingStrengthSmall_reno_eq_table4_of_eq_buffer`, and
    `Papers.arxiv_2303_10220.couplingStrengthSmall_illinois_eq_table4_of_eq_buffer`.
  - Counterexample when $b \ne B$ and $\tau \ne 1$:
    `Papers.arxiv_2303_10220.couplingStrengthSmall_compound_ne_table4_of_b_ne_B` proves
    disagreement for default Compound TCP ($\alpha = 0.125$, $k = 0.75$) at $c = 100$,
    $\widetilde{C} = 197$, $\tau = 0.1$, $b = 15$, $B = 100$, $\mathsf{w}^* = 10$.

### 3. Unnumbered Intermediate Displays in Section 3.1 (`template.tex` line 385) and Section 5.1 (`template.tex` line 1091)

- **Section 3.1 (`template.tex` line 385)**: Separating Equation (6) (line 376) into real and
  imaginary parts yields
  $$g(\mathsf{w}_m^*) + \frac{b_m}{n_m}\cos(\omega_m \tau_m) = 0, \qquad \omega_m - \frac{i(\mathsf{w}_m^*)}{\tau_m}\frac{b_m}{n_m}\sin(\omega_m \tau_m) = 0,$$
  which simplifies to Equation (7) (line 392). In the unnumbered intermediate display on line 385,
  the second relation is printed without $1/n_m$ as
  $\omega_m - \frac{i(\mathsf{w}_m^*)}{\tau_m} b_m \sin(\omega_m \tau_m) = 0$. In
  `Papers.arxiv_2303_10220.UncoupledFluid`,
  `Papers.arxiv_2303_10220.intrinsicFreqSmall_of_harmonicAnsatz` formalizes the exact complex
  derivation with $b_m / n_m$, while
  `Papers.arxiv_2303_10220.unnumbered_small_imag_balance_ne_of_bursty` proves that the unnumbered
  display without $1/n_m$ disagrees for bursty traffic ($n_m \notin \{0, 1\}$).
- **Section 5.1 (`template.tex` line 1091)**: In the proof of Theorem 5.1.1, the unnumbered
  restatement of Equation (30) (line 1041) prints
  $\frac{K_s B}{2}\sin(\Omega\tau + \phi_0)$ instead of $\frac{K_s B}{2n_c}\sin(\Omega\tau +
  \phi_0)$ (whereas lines 1041, 1082, and 1099 retain $n_c$ in the denominator). In
  `Papers.arxiv_2303_10220.Synchronisation`,
  `Papers.arxiv_2303_10220.thm1_small_buffer_synchronisation` and
  `Papers.arxiv_2303_10220.small_buffer_synchronisation_iff` use Equation (30) with
  $\frac{K_s B}{2n_c}$, and `Papers.arxiv_2303_10220.proof_line1091_ne_relOmega2_of_nc_ne_one`
  records the discrepancy when $n_c \notin \{0, 1\}$.

### 4. Theorem 5.1.1 (Equation (31), `template.tex` lines 1045--1048): Anti-Phase Stability in the Full Two-Oscillator Small-Buffer DDE (20)

- **Source location**: Section 5.1, Theorem 5.1.1 (`template.tex` lines 1045--1048, Equation (31))
  and proof (`template.tex` lines 1098--1100).
- **Statement in source**: Theorem 5.1.1 states that
  $$K_s\left(\frac{B}{n_c} - \frac{b}{n_e}\right)\cos(\Omega\tau) < 0$$
  is the necessary and sufficient condition for local stability of the synchronised state of the
  small-buffer coupled oscillators (Equation (20)), deduced in lines 1098--1100 by applying Earl
  and Strogatz (2003) to the in-phase frequency equation
  $\Omega = \omega + K_s\left(\frac{B}{n_c} - \frac{b}{n_e}\right)\sin(\Omega\tau)$.
- **Note**: Because Equation (20) contains both an all-to-all core coupling
  term $-\frac{B}{2n_c}K_s\sum_{j=1}^2 \sin(\theta_j(t-\tau) - \theta_m(t))$ and a self-delayed
  edge term $+\frac{b}{n_e}K_s\sin(\theta_m(t-\tau) - \theta_m(t))$, linearizing the full
  two-oscillator DDE (20) around the in-phase state $\theta_1(t) = \theta_2(t) = \Omega t$ splits
  into two independent characteristic equations with $a = -K_s\frac{B}{n_c}\cos(\Omega\tau)$ and
  $c = K_s\frac{b}{n_e}\cos(\Omega\tau)$:
  1. Sum (in-phase) mode: $z - (a + c)(e^{-z\tau} - 1) = 0$, whose nonzero roots lie in
     $\mathrm{Re}(z) < 0$ if and only if $a + c > 0$, i.e., Equation (31).
  2. Difference (anti-phase) mode: $z + (a + c) - c e^{-z\tau} = 0$.
  Equation (31) is exact for the in-phase Earl--Strogatz reduction (lines 1099--1100), and is
  delay-independently sufficient for full two-oscillator spectral linear stability whenever
  $2(b/n_e) \le B/n_c$ (with $0 \le b/n_e$, $K_s > 0$, $\cos(\Omega\tau) < 0$, which ensures
  $|c| \le a + c$ and $a > 0$). However, when $B/n_c < 2(b/n_e)$, Equation (31) does not guarantee
  spectral linear stability of the anti-phase mode of Equation (20):
  - When $B/n_c < b/n_e$ and $K_s > 0$, $\cos(\Omega\tau) > 0$, Equation (31) holds yet $a < 0$,
    producing a strictly positive real anti-phase eigenvalue.
  - When $b/n_e < B/n_c < 2(b/n_e)$ and $K_s > 0$, $\cos(\Omega\tau) < 0$, Equation (31) holds yet
    $|c| > a + c$, allowing purely imaginary (Hopf) anti-phase roots at critical delays $\tau$.
- **Lean formalization and counterexamples** (`Papers.arxiv_2303_10220.Synchronisation`):
  - Exact in-phase Earl--Strogatz equivalence:
    `Papers.arxiv_2303_10220.isEarlStrogatzSpectrallyStable_small_iff`.
  - Sharp delay-independent repair on the full two-oscillator DDE (20):
    `Papers.arxiv_2303_10220.isSmallInPhaseSpectrallyStable_of_two_mul_le` (and necessity of
    $K_s (B/n_c)\cos(\Omega\tau) < 0$ in
    `Papers.arxiv_2303_10220.neg_mul_cos_pos_of_isSmallInPhaseSpectrallyStable`).
  - Counterexample 1 ($B/n_c < b/n_e$):
    `Papers.arxiv_2303_10220.not_isSmallInPhaseSpectrallyStable_of_core_le_edge`
    ($K_s = 1$, $B = 1$, $n_c = 1$, $b = 2$, $n_e = 1$, $\Omega = 2\pi$, $\tau = 1$).
  - Counterexample 2 ($b/n_e < B/n_c < 2b/n_e$, Hopf root):
    `Papers.arxiv_2303_10220.not_isSmallInPhaseSpectrallyStable_hopf_witness`
    ($K_s = 1$, $B = 3$, $n_c = 1$, $b = 2$, $n_e = 1$, $\tau = 2\pi/(3\sqrt{3})$,
    $\Omega = 3\sqrt{3}/2$, exact characteristic root $z = \mathrm{i}\sqrt{3}$).

### 5. Theorem 5.2.1 (Equation (37), `template.tex` lines 1188--1191): In-Phase ($\phi_0 = 0$) Scope of Equation (37)

- **Source location**: Section 5.2, Theorem 5.2.1 (`template.tex` lines 1188--1191, Equation (37))
  and proof (`template.tex` lines 1245--1265).
- **Statement in source**: Theorem 5.2.1 states that $2 K_i \cos(\Omega\tau) < 0$ is necessary and
  sufficient for local stability of the synchronised state with frequency $\Omega > 0$ and phase
  difference $\phi_0 > 0$, while its proof on lines 1245--1265 derives the criterion via Earl and
  Strogatz (2003) specifically for the in-phase ($\phi_0 = 0$) synchronised state.
- **Note**: For the in-phase ($\phi_0 = 0$) state of Equation (27), Equation
  (27) coincides identically with the two-oscillator Earl--Strogatz model with $K = -2K_i$ and
  $f = \sin$, so $2 K_i \cos(\Omega\tau) < 0$ is indeed exact (necessary and sufficient for
  spectral linear stability modulo uniform phase shift). For out-of-phase states with
  $\phi_0 \in (\pi/2, \pi)$ (the unstable saddle branch of $\sin\phi_0 = (\omega_2 - \omega_1)/(2K_i\cos(\Omega\tau))$),
  however, Equation (37) can hold while the linearized system at $(\Omega, \phi_0)$ has a strictly
  positive real anti-phase eigenvalue.
- **Lean formalization and counterexample** (`Papers.arxiv_2303_10220.Synchronisation`):
  - Exact in-phase necessary and sufficient theorem:
    `Papers.arxiv_2303_10220.isInterInPhaseSpectrallyStable_iff` (via
    `Dynamics.isEarlStrogatzSpectrallyStable_iff`).
  - Out-of-phase counterexample:
    `Papers.arxiv_2303_10220.not_isInterSyncSpectrallyStable_outOfPhase_witness` proves that at
    $K_i = 1$, $\Omega = \pi$, $\tau = 1$, and $\phi_0 = 2\pi/3 \in (0, \pi)$, Equation (37) holds
    ($2K_i\cos(\Omega\tau) = -2 < 0$) yet `Papers.arxiv_2303_10220.IsInterSyncSpectrallyStable`
    fails due to a strictly positive real anti-phase eigenvalue.

## Source & Attribution

- **Title**: Synchronisation in TCP networks with Drop-Tail Queues
- **Author(s)**: Nizar Malangadan, Gaurav Raina, and Debayani Ghosh
- **Source**: [https://arxiv.org/abs/2303.10220](https://arxiv.org/abs/2303.10220) (formalized version: `arXiv:2303.10220v1`, submitted 2023-03-17)
- **Copyright / Public Domain Dedication**: Dedicated to the public domain (2023) by the authors under the CC0 1.0 Universal Public Domain Dedication.
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); full legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code, the source work is provided on an "as-is" basis, without any representations or warranties of any kind, express, implied, statutory, or otherwise.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2303_10220.lean` and `Papers/arxiv_2303_10220/*.lean`) and companion documentation (`README.md`) constitute an AI-generated mathematical formalization adapted from `arXiv:2303.10220v1`. Mathematical definitions, derivations, and theorem statements have been translated into Lean 4 and verified mechanically. No endorsement by, or affiliation with, the original authors is implied.

## Scope & Verification

All formalizable mathematical definitions, fluid models, exact `HasDerivAt` linearizations,
complex harmonic-ansatz intrinsic frequency derivations, coupled oscillator phase reductions,
coupling strengths, synchronisation existence and genuine spectral delay-stability theorems,
Kuramoto phase-coherence identities, large-coupling asymptotic limits, and protocol parameter
comparisons across Sections 2--6 of `arXiv:2303.10220v1` are formalized inside
`namespace Papers.arxiv_2303_10220` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems or
unproved conjectures.

The cited Earl--Strogatz (2003) delayed coupled oscillator synchronization stability theorem
(`Phys. Rev. E` 67, 036204) and symmetric two-oscillator delay stability API are proved from first
principles in the shared reusable leaf `PaperLib.Dynamics.CoupledOscillator.EarlStrogatz` on
top of `ODE.delayCharMatrix` (`PaperLib.Analysis.ODE.DelayStability`). Kuramoto complex mean
field and scalar order-parameter calculations reuse `Dynamics.kuramotoMeanField` and
`Dynamics.kuramotoOrderParam` (`PaperLib.Dynamics.PhaseReduction.PeriodicAverage`).

Minor algebraic and stability-scope discrepancies in the preprint (Table 4 entries, two unnumbered
intermediate displays, and the precise scope of the linear stability criteria in Theorems 5.1.1
and 5.2.1 on the full two-oscillator delayed differential equations) are documented with both
amended statements and compiling counterexample witnesses in
`## Formalization Notes`.

Section 6 of the paper also reports empirical packet-level simulation traces obtained using the
Network Simulator (`NS-2`, version 2.35). For Section 6, this formalization models the analytical
network topology predicates (bottleneck core capacities $197 < 100 + 100$ and $395 < 200 + 200$,
$1.97 C < C + C$, offered-load invariance between smooth and bursty access-link configurations,
and intermediate buffer dimensioning scaling $B = c \cdot \overline{RTT}/\sqrt{N}$) and proves
end-to-end joint intended-domain non-vacuity of both phase-locked and in-phase small- and
intermediate-buffer synchronisation theorems on positive default Compound TCP and network
parameters.

## Section-to-Module Mapping

| Paper Section / Table | Lean Module | Key Declarations (`Papers.arxiv_2303_10220.*`) |
|:--- |:--- |:--- |
| Section 2 & Section 3.1 (Table 1, Eqs. (1)--(4), (8)--(10)) | `Papers.arxiv_2303_10220.Protocols` | `compoundSendingWindow`, `compoundBacklogDiff`, `compoundDwndNext`, `renoWindowNext`, `illinoisWindowNext`, `genTcpFluidRHS`, `compoundWindowInc`, `compoundWindowDec`, `renoWindowInc`, `renoWindowDec`, `illinoisWindowInc`, `illinoisWindowDec`, `edgeLossSmallSmooth`, `edgeLossSmallBursty`, `intermediateBufferSize`, `edgeLossInterSmooth`, `edgeLossInterBursty`, `IsTcpEquilibrium`, `tcpElasticityG` |
| Section 3.1 (Eqs. (5)--(7), (11)--(13), Tables 2--3) | `Papers.arxiv_2303_10220.UncoupledFluid` | `genTcpLinearSmallRHS`, `hasDerivAt_genTcpFluidRHS_small_buffer`, `genTcpLinearInterRHS`, `hasDerivAt_genTcpFluidRHS_inter_buffer`, `harmonicAnsatz`, `hasDerivAt_harmonicAnsatz_small_iff`, `hasDerivAt_harmonicAnsatz_inter_iff`, `intrinsicFreqSmall`, `intrinsicFreqSmall_of_harmonicAnsatz`, `intrinsicFreqInter`, `intrinsicFreqInter_of_harmonicAnsatz`, `intrinsicFreqSmall_{compound,reno,illinois}_smooth`, `intrinsicFreqInter_{compound,reno,illinois}_smooth` |
| Section 4 (Eqs. (14)--(28)) | `Papers.arxiv_2303_10220.CoupledFluid` | `genTcpCoupledFluidRHS`, `coreLossSmallBursty`, `coreLossInterBursty`, `genTcpLinearSmallCoupledRHS`, `hasDerivAt_genTcpCoupledFluidRHS_small_buffer`, `genTcpLinearInterCoupledRHS`, `hasDerivAt_genTcpCoupledFluidRHS_inter_buffer`, `smallComplexPhaseRHS`, `smallComplexPhase_div_ansatz`, `interComplexPhaseRHS`, `interComplexPhase_div_ansatz`, `smallCoupledPhaseRHS`, `couplingStrengthSmall`, `smallEquallyCoupledRHS`, `interCoupledPhaseRHS`, `couplingStrengthInter`, `interEquallyCoupledRHS` |
| Sections 5.1--5.2 (Theorems 5.1.1 & 5.2.1, Eqs. (29)--(38)) | `Papers.arxiv_2303_10220.Synchronisation` & `PaperLib.Dynamics.CoupledOscillator.EarlStrogatz` | `syncPhaseTrajectory`, `kuramotoOrderParam_syncPhaseTrajectory`, `phaseCoherence_strictAntiOn_Icc`, `thm1_small_buffer_synchronisation`, `small_buffer_synchronisation_iff`, `hasDerivAt_smallEquallyCoupledRHS_sync`, `IsSmallSyncSpectrallyStable`, `IsSmallInPhaseSpectrallyStable`, `isEarlStrogatzSpectrallyStable_small_iff`, `isSmallInPhaseSpectrallyStable_of_two_mul_le`, `not_isSmallInPhaseSpectrallyStable_of_core_le_edge`, `not_isSmallInPhaseSpectrallyStable_hopf_witness`, `small_large_coupling_omega_tendsto_pi_div_tau`, `thm2_inter_buffer_synchronisation`, `inter_buffer_synchronisation_iff`, `interEquallyCoupledRHS_eq_earlStrogatzRHS`, `IsInterSyncSpectrallyStable`, `IsInterInPhaseSpectrallyStable`, `isInterInPhaseSpectrallyStable_iff`, `not_isInterSyncSpectrallyStable_outOfPhase_witness`, `Dynamics.isEarlStrogatzSpectrallyStable_iff` |
| Table 4, Section 5.3 & Section 6 (topology & comparative statics) | `Papers.arxiv_2303_10220.ProtocolSynchronisation` | `compoundCouplingStrengthInterSmooth`, `renoCouplingStrengthInterSmooth`, `illinoisCouplingStrengthInterSmooth`, `illinoisCouplingStrengthInter_default_ne_table4`, `compoundCouplingStrengthSmallTable4`, `couplingStrengthSmall_compound_ne_table4_of_b_ne_B`, `couplingStrengthSmall_compound_substituted_lt_of_w_lt`, `couplingStrengthSmall_compound_substituted_lt_of_tau_lt`, `couplingStrengthSmall_compound_substituted_lt_of_B_lt`, `simCoreCapacity_lt_edge_sum`, `simCoreCapacityHigh_lt_edge_sum`, `simSmoothOfferedLoad_eq_simBurstyOfferedLoad`, `intermediateBufferSize_scale_capacity` |
| End-to-end intended-domain non-vacuity | `Papers.arxiv_2303_10220.IntendedDomain` | `exists_intended_domain_small_buffer_synchronisation`, `exists_intended_domain_inter_buffer_synchronisation`, `exists_intended_domain_small_buffer_inPhase_synchronisation`, `exists_intended_domain_inter_buffer_inPhase_synchronisation` |
