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
public import Papers.arxiv_2303_10220.UncoupledFluid
public import Papers.arxiv_2303_10220.CoupledFluid

/-!
# Transport Protocol Coupling Strengths, Parameter Regimes, and Simulation Topology

Protocol-specific coupling strengths (Table 4) for Compound TCP, TCP Reno, and TCP Illinois in the
small-buffer and intermediate-buffer Drop-Tail regimes, discrepancy and errata analysis for Table 4,
parameter-regime comparative statics (both at fixed loss ratio and with the Drop-Tail packet loss
formulas substituted) from Subsection 5.3, and packet-level simulation topology, buffer
dimensioning, and intrinsic-frequency monotonicity invariants from Section 6 of Nizar Malangadan,
Gaurav Raina, and Debayani Ghosh, *Synchronisation in TCP networks with Drop-Tail Queues*
(`arXiv:2303.10220v1`, `template.tex` and
`networkDiagram.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Table 4 — Protocol Coupling Strengths & Discrepancy Analysis**:
  - `compoundCouplingStrengthInterSmooth`, `renoCouplingStrengthInterSmooth`,
    `illinoisCouplingStrengthInterSmooth`, `illinoisCouplingStrengthInterTable4`,
    `couplingStrengthInter_compound_smooth`, `couplingStrengthInter_reno_smooth`,
    `couplingStrengthInter_illinois_smooth`,
    `illinoisCouplingStrengthInterSmooth_eq_table4_iff`,
    `illinoisCouplingStrengthInter_default_ne_table4`: intermediate-buffer smooth-traffic
    ($n_c = 1$) coupling strengths $K_i$ and the TCP Illinois $\alpha_{\max}$ omission witness.
  - `compoundCouplingStrengthSmallTable4`, `renoCouplingStrengthSmallTable4`,
    `illinoisCouplingStrengthSmallTable4`,
    `edgeLossSmallSmooth_div_coreLossSmallBursty_one`,
    `couplingStrengthSmall_compound_eq_table4_of_eq_buffer`,
    `couplingStrengthSmall_reno_eq_table4_of_eq_buffer`,
    `couplingStrengthSmall_illinois_eq_table4_of_eq_buffer`,
    `couplingStrengthSmall_compound_ne_table4_of_b_ne_B`: small-buffer smooth-traffic
    ($n_e = n_c = 1$) coupling strengths $K_s$, exact $\tau^{B - b}$ delay factor in the
    edge-to-core loss ratio, equality with Table 4 when $b = B$ or $\tau = 1$, and counterexample
    on the paper's simulation parameters when $b \neq B$ and $\tau \neq 1$.
- **Subsection 5.3 — Compound, Reno, and Illinois Parameter Regimes**:
  - `couplingStrengthSmall_compound_eq_div_rpow_one_sub`,
    `couplingStrengthSmall_compound_lt_of_alpha_lt`,
    `edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w`,
    `couplingStrengthSmall_compound_lt_of_w_lt`: Case (i) ($0 < k < 1$) small-buffer coupling
    strength formula and comparative statics in $\alpha$ and $\mathsf{w}^*$.
  - `couplingStrengthSmall_compound_zero`, `compoundWindowDec_half_eq_reno`,
    `compoundWindowDec_eq_illinois`, `couplingStrengthSmall_compound_one_zero_eq_reno`,
    `couplingStrengthSmall_compound_zero_eq_illinois`,
    `couplingStrengthInter_compound_one_zero_eq_reno`,
    `couplingStrengthInter_compound_zero_eq_illinois`,
    `compoundCouplingStrengthInterSmooth_one_half_zero_eq_reno`,
    `compoundCouplingStrengthInterSmooth_zero_eq_illinois`,
    `couplingStrengthSmall_reno_lt_of_w_lt`, `couplingStrengthSmall_illinois_lt_of_w_lt`,
    `couplingStrengthSmall_compound_lt_of_tau_lt`, `couplingStrengthSmall_reno_lt_of_tau_lt`,
    `couplingStrengthSmall_illinois_lt_of_tau_lt`: Case (ii) ($k = 0$) reductions to TCP Reno and
    TCP Illinois for both $K_s$ and $K_i$ and comparative statics in $\mathsf{w}^*$ and $\tau$.
  - `compoundWindowInc_one`, `couplingStrengthSmall_compound_one`: Case (iii) ($k = 1$)
    window-independent increase rate and coupling strength.
  - `edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau`,
    `couplingStrengthSmall_compound_substituted_lt_of_w_lt`,
    `couplingStrengthSmall_reno_substituted_lt_of_w_lt`,
    `couplingStrengthSmall_illinois_substituted_lt_of_w_lt`,
    `couplingStrengthSmall_compound_substituted_lt_of_tau_lt`,
    `couplingStrengthSmall_reno_substituted_lt_of_tau_lt`,
    `couplingStrengthSmall_illinois_substituted_lt_of_tau_lt`,
    `couplingStrengthSmall_lt_of_B_lt_of_core_congested`,
    `effectiveCouplingSmall_lt_of_B_lt_of_core_congested`,
    `couplingStrengthSmall_compound_substituted_lt_of_B_lt`: full loss-substituted small-buffer
    comparative statics in $\mathsf{w}^*$, $\tau$, and core buffer size $B$.
  - `compoundCouplingStrengthInterSmooth_scale_cTilde`,
    `compoundCouplingStrengthInterSmooth_lt_of_cTilde_lt`,
    `renoCouplingStrengthInterSmooth_scale_cTilde`,
    `renoCouplingStrengthInterSmooth_lt_of_cTilde_lt`,
    `illinoisCouplingStrengthInterSmooth_scale_cTilde`,
    `illinoisCouplingStrengthInterSmooth_lt_of_cTilde_lt`: intermediate-buffer coupling strength
    proportionality and strict monotonicity in core link capacity $\widetilde{C}$.
- **Section 6 — Simulation Topology, Buffer Dimensioning, and Frequency Monotonicity**:
  - `simEdgeCapacity`, `simCoreCapacity`, `simCrossTrafficCapacity`,
    `simCoreCapacity_lt_edge_sum`, `simEdgeCapacityHigh`, `simCoreCapacityHigh`,
    `simCoreCapacityHigh_lt_edge_sum`, `simCoreCapacityRatio`,
    `simCoreCapacityRatio_mul_lt_edge_sum`, `simSmoothFlows`, `simSmoothAccessRate`,
    `simBurstyFlows`, `simBurstyAccessRate`, `simSmoothOfferedLoad_eq_simBurstyOfferedLoad`,
    `intermediateBufferSize_scale_capacity`, `intermediateBufferSize_lt_of_capacity_lt`,
    `intrinsicFreqSmall_lt_of_tau_lt`, `compoundIntrinsicFreqInterSmooth_lt_of_tau_lt`.

## Source correspondence

Sections 5.1 (Table 4), 5.3, and 6 of `template.tex` and
`networkDiagram.tex`:
- Table 4 (`\label{table:couplingStrengths}`, lines 993--1025):
  `compoundCouplingStrengthInterSmooth`, `renoCouplingStrengthInterSmooth`,
  `illinoisCouplingStrengthInterSmooth`, `illinoisCouplingStrengthInterTable4`,
  `compoundCouplingStrengthSmallTable4`, `renoCouplingStrengthSmallTable4`,
  `illinoisCouplingStrengthSmallTable4`.
- Subsection 5.3 (lines 1278--1330): Compound, Reno, and Illinois parameter-regime comparative
  statics and capacity-ratio bottleneck condition (`simCoreCapacityRatio`).
- Section 6 (`\label{section:simulations}`, lines 1471--1508, `networkDiagram.tex`): simulation
  topology constants (both 100/197 Mbps and 200/395 Mbps bottleneck scenarios), offered-load
  invariance, intermediate-buffer capacity scaling, and intrinsic-frequency monotonicity in $\tau$.

## Formalization Notes

1. **Table 4, TCP Illinois intermediate-buffer coupling strength (`template.tex` line 1014)**:
   Substituting $i(\mathsf{w}^*) = \alpha_{\max}/\mathsf{w}^*$ and
   $d(\mathsf{w}^*) = \beta_{\min}\mathsf{w}^*$ from Table 1 into Eq. (28) with $n_c = 1$ yields
   $K_i = (\alpha_{\max}/(\mathsf{w}^*)^2 + \beta_{\min})\widetilde{C}/4$, whereas Table 4 writes
   $(1/(\mathsf{w}^*)^2 + \beta_{\min})\widetilde{C}/4$, replacing $\alpha_{\max}$ by $1$
   (`couplingStrengthInter_illinois_smooth`,
   `illinoisCouplingStrengthInterSmooth_eq_table4_iff`,
   `illinoisCouplingStrengthInter_default_ne_table4`).
2. **Table 4, small-buffer coupling strengths (`template.tex` lines 1008, 1010, 1013)**:
   Substituting $p(\mathsf{w}^*) = (\mathsf{w}^*/(c\tau))^b$ (Eq. (2)) and
   $p_c(\mathsf{w}^*, \mathsf{w}^*) = (2\mathsf{w}^*/(\widetilde{C}\tau))^B$ (Eq. (15) with
   $n_c = 1$) into Eq. (21) yields
   $p(\mathsf{w}^*)/p_c(\mathsf{w}^*, \mathsf{w}^*) =
   \tau^{B - b} (\mathsf{w}^*/c)^b / (2\mathsf{w}^*/\widetilde{C})^B$
   (`edgeLossSmallSmooth_div_coreLossSmallBursty_one`). Table 4 omits $\tau^{B - b}$, which
   equals $1$ when $b = B$ or $\tau = 1$ (`couplingStrengthSmall_compound_eq_table4_of_eq_buffer`)
   but differs when $b \neq B$ and $\tau \neq 1$
   (`couplingStrengthSmall_compound_ne_table4_of_b_ne_B`).
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

/-! ### Smooth-Traffic Coupling Strengths and Discrepancy Analysis -/

/-- Smooth-traffic ($n_c = 1$) intermediate-buffer coupling strength for Compound TCP:
$$K_i = \bigl(\alpha (\mathsf{w}^*)^{k-2} + \beta\bigr)\frac{\widetilde{C}}{4}.$$ -/
def compoundCouplingStrengthInterSmooth (α β k cTilde w_eq : ℝ) : ℝ :=
  (α * w_eq ^ (k - 2) + β) * (cTilde / 4)

/-- Definitional unfolding of `compoundCouplingStrengthInterSmooth`. -/
theorem compoundCouplingStrengthInterSmooth_def (α β k cTilde w_eq : ℝ) :
    compoundCouplingStrengthInterSmooth α β k cTilde w_eq =
      (α * w_eq ^ (k - 2) + β) * (cTilde / 4) := by rfl

/-- Evaluating `couplingStrengthInter` for Compound TCP with smooth core traffic ($n_c = 1$) and
$\mathsf{w}^* > 0$ yields `compoundCouplingStrengthInterSmooth`. -/
theorem couplingStrengthInter_compound_smooth
    (α β k cTilde τ : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    couplingStrengthInter (compoundWindowInc α k w_eq) (compoundWindowDec β w_eq)
      cTilde 1 τ w_eq =
    compoundCouplingStrengthInterSmooth α β k cTilde w_eq := by
  rw [couplingStrengthInter_one, compoundCouplingStrengthInterSmooth_def,
    compoundWindowInc_def, compoundWindowDec_def]
  have hpow : w_eq ^ (k - 1) / w_eq = w_eq ^ (k - 2) := by
    rw [← Real.rpow_sub_one hw.ne' (k - 1)]
    ring_nf
  rw [add_div, mul_div_assoc, hpow, mul_div_cancel_right₀ β hw.ne']

/-- Smooth-traffic ($n_c = 1$) intermediate-buffer coupling strength for TCP Reno:
$$K_i = \left(\frac{2}{(\mathsf{w}^*)^2} + 1\right)\frac{\widetilde{C}}{8}.$$ -/
def renoCouplingStrengthInterSmooth (cTilde w_eq : ℝ) : ℝ :=
  (2 / w_eq ^ 2 + 1) * (cTilde / 8)

/-- Definitional unfolding of `renoCouplingStrengthInterSmooth`. -/
theorem renoCouplingStrengthInterSmooth_def (cTilde w_eq : ℝ) :
    renoCouplingStrengthInterSmooth cTilde w_eq = (2 / w_eq ^ 2 + 1) * (cTilde / 8) := by rfl

/-- Evaluating `couplingStrengthInter` for TCP Reno with smooth core traffic ($n_c = 1$) and
$\mathsf{w}^* > 0$ yields `renoCouplingStrengthInterSmooth`. -/
theorem couplingStrengthInter_reno_smooth
    (cTilde τ : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    couplingStrengthInter (renoWindowInc w_eq) (renoWindowDec w_eq) cTilde 1 τ w_eq =
      renoCouplingStrengthInterSmooth cTilde w_eq := by
  rw [couplingStrengthInter_one, renoCouplingStrengthInterSmooth_def,
    renoWindowInc_def, renoWindowDec_def]
  have hw_ne : w_eq ≠ 0 := hw.ne'
  field_simp
  ring

/-- Repaired smooth-traffic ($n_c = 1$) intermediate-buffer coupling strength for TCP Illinois
retaining $\alpha_{\max}$ from $i(\mathsf{w}^*) = \alpha_{\max}/\mathsf{w}^*$:
$$K_i =
\left(\frac{\alpha_{\max}}{(\mathsf{w}^*)^2} + \beta_{\min}\right)\frac{\widetilde{C}}{4}.$$ -/
def illinoisCouplingStrengthInterSmooth (α_max β_min cTilde w_eq : ℝ) : ℝ :=
  (α_max / w_eq ^ 2 + β_min) * (cTilde / 4)

/-- Definitional unfolding of `illinoisCouplingStrengthInterSmooth`. -/
theorem illinoisCouplingStrengthInterSmooth_def (α_max β_min cTilde w_eq : ℝ) :
    illinoisCouplingStrengthInterSmooth α_max β_min cTilde w_eq =
      (α_max / w_eq ^ 2 + β_min) * (cTilde / 4) := by rfl

/-- Verbatim tabulated formula for the intermediate-buffer coupling strength of TCP Illinois,
which writes $1/(\mathsf{w}^*)^2$ in place of $\alpha_{\max}/(\mathsf{w}^*)^2$:
$$K_i^{\mathrm{tab}} =
\left(\frac{1}{(\mathsf{w}^*)^2} + \beta_{\min}\right)\frac{\widetilde{C}}{4}.$$ -/
def illinoisCouplingStrengthInterTable4 (β_min cTilde w_eq : ℝ) : ℝ :=
  (1 / w_eq ^ 2 + β_min) * (cTilde / 4)

/-- Definitional unfolding of `illinoisCouplingStrengthInterTable4`. -/
theorem illinoisCouplingStrengthInterTable4_def (β_min cTilde w_eq : ℝ) :
    illinoisCouplingStrengthInterTable4 β_min cTilde w_eq =
      (1 / w_eq ^ 2 + β_min) * (cTilde / 4) := by rfl

/-- Evaluating `couplingStrengthInter` for TCP Illinois with smooth core traffic ($n_c = 1$) and
$\mathsf{w}^* > 0$ yields `illinoisCouplingStrengthInterSmooth`. -/
theorem couplingStrengthInter_illinois_smooth
    (α_max β_min cTilde τ : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    couplingStrengthInter (illinoisWindowInc α_max w_eq) (illinoisWindowDec β_min w_eq)
      cTilde 1 τ w_eq =
    illinoisCouplingStrengthInterSmooth α_max β_min cTilde w_eq := by
  rw [couplingStrengthInter_one, illinoisCouplingStrengthInterSmooth_def,
    illinoisWindowInc_def, illinoisWindowDec_def]
  have hw_ne : w_eq ≠ 0 := hw.ne'
  field_simp

/-- For nonzero core capacity $\widetilde{C} \neq 0$ and equilibrium window $\mathsf{w}^* \neq 0$,
the exact TCP Illinois intermediate-buffer coupling strength agrees with
`illinoisCouplingStrengthInterTable4` if and only if $\alpha_{\max} = 1$. -/
theorem illinoisCouplingStrengthInterSmooth_eq_table4_iff
    {α_max β_min cTilde w_eq : ℝ} (hc : cTilde ≠ 0) (hw : w_eq ≠ 0) :
    illinoisCouplingStrengthInterSmooth α_max β_min cTilde w_eq =
      illinoisCouplingStrengthInterTable4 β_min cTilde w_eq ↔ α_max = 1 := by
  rw [illinoisCouplingStrengthInterSmooth_def, illinoisCouplingStrengthInterTable4_def]
  have hc4 : cTilde / 4 ≠ 0 := div_ne_zero hc (by norm_num)
  have hw2 : w_eq ^ 2 ≠ 0 := pow_ne_zero 2 hw
  rw [mul_left_inj' hc4, add_left_inj, div_left_inj₀ hw2]

/-- On the default TCP Illinois parameters ($\alpha_{\max} = 10$, $\beta_{\min} = 0.125$), the
exact intermediate-buffer coupling strength differs from `illinoisCouplingStrengthInterTable4`
for all $\widetilde{C} > 0$ and $\mathsf{w}^* > 0$. -/
theorem illinoisCouplingStrengthInter_default_ne_table4
    (τ : ℝ) {cTilde w_eq : ℝ} (hc : 0 < cTilde) (hw : 0 < w_eq) :
    couplingStrengthInter
      (illinoisWindowInc illinoisDefaultAlphaMax w_eq)
      (illinoisWindowDec illinoisDefaultBetaMin w_eq) cTilde 1 τ w_eq ≠
    illinoisCouplingStrengthInterTable4 illinoisDefaultBetaMin cTilde w_eq := by
  rw [couplingStrengthInter_illinois_smooth _ _ _ _ hw, Ne,
    illinoisCouplingStrengthInterSmooth_eq_table4_iff hc.ne' hw.ne',
    illinoisDefaultAlphaMax_def]
  norm_num

/-- Tabulated small-buffer smooth-traffic coupling strength for Compound TCP omitting the
$\tau^{B - b}$ delay factor:
$$K_s^{\mathrm{tab}} = \frac{\alpha (\mathsf{w}^*)^{k-1}}
{\tau\bigl(1 + (\mathsf{w}^*/c)^b / (2\mathsf{w}^*/\widetilde{C})^B\bigr)}.$$ -/
def compoundCouplingStrengthSmallTable4 (α k τ c cTilde b B w_eq : ℝ) : ℝ :=
  (α * w_eq ^ (k - 1)) / (τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B))

/-- Definitional unfolding of `compoundCouplingStrengthSmallTable4`. -/
theorem compoundCouplingStrengthSmallTable4_def (α k τ c cTilde b B w_eq : ℝ) :
    compoundCouplingStrengthSmallTable4 α k τ c cTilde b B w_eq =
      (α * w_eq ^ (k - 1)) / (τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B)) := by rfl

/-- Tabulated small-buffer smooth-traffic coupling strength for TCP Reno omitting the
$\tau^{B - b}$ delay factor:
$$K_s^{\mathrm{tab}} = \frac{1}
{\mathsf{w}^* \tau\bigl(1 + (\mathsf{w}^*/c)^b / (2\mathsf{w}^*/\widetilde{C})^B\bigr)}.$$ -/
def renoCouplingStrengthSmallTable4 (τ c cTilde b B w_eq : ℝ) : ℝ :=
  1 / (w_eq * τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B))

/-- Definitional unfolding of `renoCouplingStrengthSmallTable4`. -/
theorem renoCouplingStrengthSmallTable4_def (τ c cTilde b B w_eq : ℝ) :
    renoCouplingStrengthSmallTable4 τ c cTilde b B w_eq =
      1 / (w_eq * τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B)) := by rfl

/-- Tabulated small-buffer smooth-traffic coupling strength for TCP Illinois omitting the
$\tau^{B - b}$ delay factor:
$$K_s^{\mathrm{tab}} = \frac{\alpha_{\max}}
{\mathsf{w}^* \tau\bigl(1 + (\mathsf{w}^*/c)^b / (2\mathsf{w}^*/\widetilde{C})^B\bigr)}.$$ -/
def illinoisCouplingStrengthSmallTable4 (α_max τ c cTilde b B w_eq : ℝ) : ℝ :=
  α_max / (w_eq * τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B))

/-- Definitional unfolding of `illinoisCouplingStrengthSmallTable4`. -/
theorem illinoisCouplingStrengthSmallTable4_def (α_max τ c cTilde b B w_eq : ℝ) :
    illinoisCouplingStrengthSmallTable4 α_max τ c cTilde b B w_eq =
      α_max / (w_eq * τ * (1 + (w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B)) := by rfl

/-- For smooth traffic ($n_e = n_c = 1$) with common round-trip delay $\tau > 0$ and symmetric
equilibrium window $\mathsf{w}^* > 0$, the small-buffer edge-to-core packet loss ratio retains the
delay factor $\tau^{B - b}$:
$$\frac{p(\mathsf{w}^*)}{p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)} =
\tau^{B - b} \frac{(\mathsf{w}^*/c)^b}{(2\mathsf{w}^*/\widetilde{C})^B}.$$ -/
theorem edgeLossSmallSmooth_div_coreLossSmallBursty_one
    {c cTilde τ w_eq : ℝ} (b B : ℝ)
    (hc : 0 < c) (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w_eq) :
    edgeLossSmallSmooth c τ b w_eq / coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq =
      τ ^ (B - b) * ((w_eq / c) ^ b / (2 * w_eq / cTilde) ^ B) := by
  rw [edgeLossSmallSmooth_def, coreLossSmallBursty_def, div_one, one_mul]
  have h1 : w_eq / (c * τ) = (w_eq / c) / τ := by ring
  have h2 : (w_eq / τ + w_eq / τ) / cTilde = (2 * w_eq / cTilde) / τ := by ring
  rw [h1, h2, Real.div_rpow (div_pos hw hc).le hτ.le,
    Real.div_rpow (div_pos (mul_pos two_pos hw) hcTilde).le hτ.le,
    Real.rpow_sub hτ B b]
  have hτb : τ ^ b ≠ 0 := (Real.rpow_pos_of_pos hτ b).ne'
  have hτB : τ ^ B ≠ 0 := (Real.rpow_pos_of_pos hτ B).ne'
  field_simp

/-- When the edge and core Drop-Tail buffer sizes are equal ($b = B$) or the round-trip time is
normalized to $\tau = 1$, the exact small-buffer coupling strength for Compound TCP coincides with
`compoundCouplingStrengthSmallTable4`. -/
theorem couplingStrengthSmall_compound_eq_table4_of_eq_buffer
    (α k : ℝ) {τ c cTilde b B w_eq : ℝ}
    (hc : 0 < c) (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w_eq)
    (hb : b = B ∨ τ = 1) :
    couplingStrengthSmall (compoundWindowInc α k w_eq) τ
      (edgeLossSmallSmooth c τ b w_eq)
      (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) =
    compoundCouplingStrengthSmallTable4 α k τ c cTilde b B w_eq := by
  rw [couplingStrengthSmall_def, compoundCouplingStrengthSmallTable4_def,
    compoundWindowInc_def, edgeLossSmallSmooth_div_coreLossSmallBursty_one b B hc hcTilde hτ hw]
  have hτ_pow : τ ^ (B - b) = 1 := by
    rcases hb with rfl | rfl
    · rw [sub_self, Real.rpow_zero]
    · exact Real.one_rpow (B - b)
  rw [hτ_pow, one_mul]

/-- When $b = B$ or $\tau = 1$, the exact small-buffer coupling strength for TCP Reno coincides
with `renoCouplingStrengthSmallTable4`. -/
theorem couplingStrengthSmall_reno_eq_table4_of_eq_buffer
    {τ c cTilde b B w_eq : ℝ}
    (hc : 0 < c) (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w_eq)
    (hb : b = B ∨ τ = 1) :
    couplingStrengthSmall (renoWindowInc w_eq) τ
      (edgeLossSmallSmooth c τ b w_eq)
      (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) =
    renoCouplingStrengthSmallTable4 τ c cTilde b B w_eq := by
  rw [couplingStrengthSmall_def, renoCouplingStrengthSmallTable4_def,
    renoWindowInc_def, edgeLossSmallSmooth_div_coreLossSmallBursty_one b B hc hcTilde hτ hw]
  have hτ_pow : τ ^ (B - b) = 1 := by
    rcases hb with rfl | rfl
    · rw [sub_self, Real.rpow_zero]
    · exact Real.one_rpow (B - b)
  rw [hτ_pow, one_mul, div_div, ← mul_assoc]

/-- When $b = B$ or $\tau = 1$, the exact small-buffer coupling strength for TCP Illinois coincides
with `illinoisCouplingStrengthSmallTable4`. -/
theorem couplingStrengthSmall_illinois_eq_table4_of_eq_buffer
    (α_max : ℝ) {τ c cTilde b B w_eq : ℝ}
    (hc : 0 < c) (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w_eq)
    (hb : b = B ∨ τ = 1) :
    couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ
      (edgeLossSmallSmooth c τ b w_eq)
      (coreLossSmallBursty cTilde B 1 τ τ w_eq w_eq) =
    illinoisCouplingStrengthSmallTable4 α_max τ c cTilde b B w_eq := by
  rw [couplingStrengthSmall_def, illinoisCouplingStrengthSmallTable4_def,
    illinoisWindowInc_def, edgeLossSmallSmooth_div_coreLossSmallBursty_one b B hc hcTilde hτ hw]
  have hτ_pow : τ ^ (B - b) = 1 := by
    rcases hb with rfl | rfl
    · rw [sub_self, Real.rpow_zero]
    · exact Real.one_rpow (B - b)
  rw [hτ_pow, one_mul, div_div, ← mul_assoc]

/-- Concrete discrepancy witness on the default Compound TCP and simulation parameters
($\alpha = 0.125$, $k = 0.75$, $c = 100$, $\widetilde{C} = 197$, $\tau = 0.1$, $b = 15$,
$B = 100$, $\mathsf{w}^* = 10$): because $b \neq B$ and $\tau \neq 1$, the exact small-buffer
coupling strength differs from `compoundCouplingStrengthSmallTable4`. -/
theorem couplingStrengthSmall_compound_ne_table4_of_b_ne_B :
    couplingStrengthSmall
      (compoundWindowInc compoundDefaultAlpha compoundDefaultK 10) 0.1
      (edgeLossSmallSmooth 100 0.1 15 10)
      (coreLossSmallBursty 197 100 1 0.1 0.1 10 10) ≠
    compoundCouplingStrengthSmallTable4
      compoundDefaultAlpha compoundDefaultK 0.1 100 197 15 100 10 := by
  rw [couplingStrengthSmall_def, compoundCouplingStrengthSmallTable4_def, compoundWindowInc_def,
    edgeLossSmallSmooth_div_coreLossSmallBursty_one 15 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  set inc10 := compoundDefaultAlpha * (10 : ℝ) ^ (compoundDefaultK - 1)
  set R := ((10 : ℝ) / 100) ^ (15 : ℝ) / (2 * 10 / 197) ^ (100 : ℝ)
  have hinc_pos : 0 < inc10 :=
    mul_pos compoundDefaultAlpha_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hR_pos : 0 < R :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hpow_pos : 0 < (0.1 : ℝ) ^ (100 - 15 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt : (0.1 : ℝ) ^ (100 - 15 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hden1 : 0 < (0.1 : ℝ) * (1 + (0.1 : ℝ) ^ (100 - 15 : ℝ) * R) := by positivity
  have hden_lt : (0.1 : ℝ) * (1 + (0.1 : ℝ) ^ (100 - 15 : ℝ) * R) < (0.1 : ℝ) * (1 + R) := by
    nlinarith
  exact (div_lt_div_of_pos_left hinc_pos hden1 hden_lt).ne'

/-! ### Compound, Reno, and Illinois Parameter Regimes -/

/-- Small-buffer coupling strength rearrangement for Compound TCP:
$$K_s = \frac{\alpha}{(\mathsf{w}^*)^{1-k} \tau
\bigl(1 + p(\mathsf{w}^*)/p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)\bigr)}.$$ -/
theorem couplingStrengthSmall_compound_eq_div_rpow_one_sub
    (α k τ p_edge p_core : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    couplingStrengthSmall (compoundWindowInc α k w_eq) τ p_edge p_core =
      α / (w_eq ^ (1 - k) * τ * (1 + p_edge / p_core)) := by
  rw [couplingStrengthSmall_def, compoundWindowInc_def]
  have hsub : k - 1 = -(1 - k) := by ring
  rw [hsub, Real.rpow_neg hw.le, ← div_eq_mul_inv, div_div]
  ring

/-- Increasing the Compound TCP scalability parameter $\alpha$ strictly increases the small-buffer
coupling strength $K_s$. -/
theorem couplingStrengthSmall_compound_lt_of_alpha_lt
    {α₁ α₂ k τ p_edge p_core w_eq : ℝ}
    (hα : α₁ < α₂) (hw : 0 < w_eq) (hτ : 0 < τ) (hp : 0 ≤ p_edge / p_core) :
    couplingStrengthSmall (compoundWindowInc α₁ k w_eq) τ p_edge p_core <
      couplingStrengthSmall (compoundWindowInc α₂ k w_eq) τ p_edge p_core := by
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def,
    compoundWindowInc_def, compoundWindowInc_def]
  have hinc : α₁ * w_eq ^ (k - 1) < α₂ * w_eq ^ (k - 1) :=
    mul_lt_mul_of_pos_right hα (Real.rpow_pos_of_pos hw (k - 1))
  exact div_lt_div_of_pos_right hinc (mul_pos hτ (by linarith))

/-- When the normalized buffer exponents match ($b / n_e = B / n_c$), the small-buffer edge-to-core
packet loss ratio $p(\mathsf{w}^*)/p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)$ is independent of
both the equilibrium window size $\mathsf{w}^*$ and the common round-trip delay $\tau$:
$$\frac{p(\mathsf{w}^*)}{p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)} =
\frac{n_c}{n_e}\left(\frac{\widetilde{C}}{2 c'}\right)^{b / n_e}.$$ -/
theorem edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau
    {c' cTilde τ b n_e B n_c w : ℝ}
    (hc' : 0 < c') (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w)
    (hB : b / n_e = B / n_c) :
    edgeLossSmallBursty c' τ b n_e w / coreLossSmallBursty cTilde B n_c τ τ w w =
      (n_c / n_e) * (cTilde / (2 * c')) ^ (b / n_e) := by
  rw [edgeLossSmallBursty_def, coreLossSmallBursty_def, ← hB]
  have hpos1 : 0 ≤ w / (c' * τ) := (div_pos hw (mul_pos hc' hτ)).le
  have hpos2 : 0 ≤ (w / τ + w / τ) / cTilde :=
    (div_pos (add_pos (div_pos hw hτ) (div_pos hw hτ)) hcTilde).le
  have hratio : (w / (c' * τ)) / ((w / τ + w / τ) / cTilde) = cTilde / (2 * c') := by
    have hw_ne : w ≠ 0 := hw.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hc'_ne : c' ≠ 0 := hc'.ne'
    have hcTilde_ne : cTilde ≠ 0 := hcTilde.ne'
    field_simp
    ring
  rw [mul_div_mul_comm, ← Real.div_rpow hpos1 hpos2, hratio]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- When the normalized buffer exponents match ($b / n_e = B / n_c$), the small-buffer edge-to-core
packet loss ratio $p(\mathsf{w}^*)/p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)$ is independent of
the equilibrium window size $\mathsf{w}^*$. -/
theorem edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w
    {c' cTilde τ b n_e B n_c w : ℝ}
    (hc' : 0 < c') (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hw : 0 < w)
    (hB : b / n_e = B / n_c) :
    edgeLossSmallBursty c' τ b n_e w / coreLossSmallBursty cTilde B n_c τ τ w w =
      (n_c / n_e) * (cTilde / (2 * c')) ^ (b / n_e) :=
  edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau hc' hcTilde hτ hw hB

/-- For $k < 1$ (including $0 < k < 1$ and $k = 0$) and fixed edge-to-core loss ratio
$p_{\mathrm{edge}}/p_{\mathrm{core}} \ge 0$, increasing the equilibrium window size $\mathsf{w}^*$
strictly decreases the Compound TCP small-buffer coupling strength $K_s$. -/
theorem couplingStrengthSmall_compound_lt_of_w_lt
    {α k τ p_edge p_core w₁ w₂ : ℝ}
    (hα : 0 < α) (hk : k < 1) (hτ : 0 < τ) (hp : 0 ≤ p_edge / p_core)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (compoundWindowInc α k w₂) τ p_edge p_core <
      couplingStrengthSmall (compoundWindowInc α k w₁) τ p_edge p_core := by
  have hw₂ : 0 < w₂ := lt_trans hw₁ hw
  rw [couplingStrengthSmall_compound_eq_div_rpow_one_sub α k τ p_edge p_core hw₁,
    couplingStrengthSmall_compound_eq_div_rpow_one_sub α k τ p_edge p_core hw₂]
  have hpow_lt : w₁ ^ (1 - k) < w₂ ^ (1 - k) :=
    Real.rpow_lt_rpow hw₁.le hw (sub_pos.mpr hk)
  have hfactor_pos : 0 < τ * (1 + p_edge / p_core) := mul_pos hτ (by linarith)
  have hden1 : 0 < w₁ ^ (1 - k) * τ * (1 + p_edge / p_core) := by
    have h1 : 0 < w₁ ^ (1 - k) := Real.rpow_pos_of_pos hw₁ (1 - k)
    positivity
  have hden_lt :
      w₁ ^ (1 - k) * τ * (1 + p_edge / p_core) < w₂ ^ (1 - k) * τ * (1 + p_edge / p_core) := by
    nlinarith
  exact div_lt_div_of_pos_left hα hden1 hden_lt

/-- Small-buffer coupling strength for Compound TCP at $k = 0$:
$$K_s = \frac{\alpha}{\mathsf{w}^* \tau
\bigl(1 + p(\mathsf{w}^*)/p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)\bigr)}.$$ -/
theorem couplingStrengthSmall_compound_zero
    (α τ p_edge p_core w_eq : ℝ) :
    couplingStrengthSmall (compoundWindowInc α 0 w_eq) τ p_edge p_core =
      α / (w_eq * τ * (1 + p_edge / p_core)) := by
  rw [couplingStrengthSmall_def, compoundWindowInc_def, zero_sub, Real.rpow_neg_one,
    ← div_eq_mul_inv, div_div, ← mul_assoc]

/-- Setting $\beta = 0.5$ in the Compound TCP window decrease function recovers the TCP Reno
window decrease function. -/
theorem compoundWindowDec_half_eq_reno (w_eq : ℝ) :
    compoundWindowDec 0.5 w_eq = renoWindowDec w_eq := by
  rw [compoundWindowDec_def, renoWindowDec_def]
  ring

/-- Setting $\beta = \beta_{\min}$ in the Compound TCP window decrease function recovers the TCP
Illinois window decrease function. -/
theorem compoundWindowDec_eq_illinois (β_min w_eq : ℝ) :
    compoundWindowDec β_min w_eq = illinoisWindowDec β_min w_eq :=
  compoundWindowDec_eq_illinoisWindowDec β_min w_eq

/-- Setting $\alpha = 1$ and $k = 0$ in the Compound TCP small-buffer coupling strength recovers
the TCP Reno small-buffer coupling strength. -/
theorem couplingStrengthSmall_compound_one_zero_eq_reno
    (τ p_edge p_core w_eq : ℝ) :
    couplingStrengthSmall (compoundWindowInc 1 0 w_eq) τ p_edge p_core =
      couplingStrengthSmall (renoWindowInc w_eq) τ p_edge p_core := by
  rw [compoundWindowInc_one_zero_eq_renoWindowInc]

/-- Setting $\alpha = \alpha_{\max}$ and $k = 0$ in the Compound TCP small-buffer coupling strength
recovers the TCP Illinois small-buffer coupling strength. -/
theorem couplingStrengthSmall_compound_zero_eq_illinois
    (α_max τ p_edge p_core w_eq : ℝ) :
    couplingStrengthSmall (compoundWindowInc α_max 0 w_eq) τ p_edge p_core =
      couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ p_edge p_core := by
  rw [compoundWindowInc_zero_eq_illinoisWindowInc]

/-- Setting $\alpha = 1$, $\beta = 0.5$, and $k = 0$ in the Compound TCP intermediate-buffer
coupling strength recovers the TCP Reno intermediate-buffer coupling strength for arbitrary
burstiness $n_c$. -/
theorem couplingStrengthInter_compound_one_zero_eq_reno
    (cTilde n_c τ w_eq : ℝ) :
    couplingStrengthInter (compoundWindowInc 1 0 w_eq) (compoundWindowDec 0.5 w_eq)
      cTilde n_c τ w_eq =
    couplingStrengthInter (renoWindowInc w_eq) (renoWindowDec w_eq) cTilde n_c τ w_eq := by
  rw [compoundWindowInc_one_zero_eq_renoWindowInc, compoundWindowDec_half_eq_reno]

/-- Setting $\alpha = \alpha_{\max}$, $\beta = \beta_{\min}$, and $k = 0$ in the Compound TCP
intermediate-buffer coupling strength recovers the TCP Illinois intermediate-buffer coupling
strength for arbitrary burstiness $n_c$. -/
theorem couplingStrengthInter_compound_zero_eq_illinois
    (α_max β_min cTilde n_c τ w_eq : ℝ) :
    couplingStrengthInter (compoundWindowInc α_max 0 w_eq) (compoundWindowDec β_min w_eq)
      cTilde n_c τ w_eq =
    couplingStrengthInter (illinoisWindowInc α_max w_eq) (illinoisWindowDec β_min w_eq)
      cTilde n_c τ w_eq := by
  rw [compoundWindowInc_zero_eq_illinoisWindowInc, compoundWindowDec_eq_illinois]

/-- Setting $\alpha = 1$, $\beta = 0.5$, and $k = 0$ in the smooth-traffic intermediate-buffer
Compound TCP coupling strength recovers the TCP Reno formula. -/
theorem compoundCouplingStrengthInterSmooth_one_half_zero_eq_reno
    (cTilde : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    compoundCouplingStrengthInterSmooth 1 0.5 0 cTilde w_eq =
      renoCouplingStrengthInterSmooth cTilde w_eq := by
  rw [← couplingStrengthInter_compound_smooth 1 0.5 0 cTilde 1 hw,
    couplingStrengthInter_compound_one_zero_eq_reno,
    couplingStrengthInter_reno_smooth cTilde 1 hw]

/-- Setting $\alpha = \alpha_{\max}$, $\beta = \beta_{\min}$, and $k = 0$ in the smooth-traffic
intermediate-buffer Compound TCP coupling strength recovers the TCP Illinois formula. -/
theorem compoundCouplingStrengthInterSmooth_zero_eq_illinois
    (α_max β_min cTilde : ℝ) {w_eq : ℝ} (hw : 0 < w_eq) :
    compoundCouplingStrengthInterSmooth α_max β_min 0 cTilde w_eq =
      illinoisCouplingStrengthInterSmooth α_max β_min cTilde w_eq := by
  rw [← couplingStrengthInter_compound_smooth α_max β_min 0 cTilde 1 hw,
    couplingStrengthInter_compound_zero_eq_illinois,
    couplingStrengthInter_illinois_smooth α_max β_min cTilde 1 hw]

/-- Increasing the equilibrium window size $\mathsf{w}^*$ strictly decreases the TCP Reno
small-buffer coupling strength $K_s$ at fixed edge-to-core loss ratio. -/
theorem couplingStrengthSmall_reno_lt_of_w_lt
    {τ p_edge p_core w₁ w₂ : ℝ}
    (hτ : 0 < τ) (hp : 0 ≤ p_edge / p_core) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (renoWindowInc w₂) τ p_edge p_core <
      couplingStrengthSmall (renoWindowInc w₁) τ p_edge p_core := by
  rw [← couplingStrengthSmall_compound_one_zero_eq_reno,
    ← couplingStrengthSmall_compound_one_zero_eq_reno]
  exact couplingStrengthSmall_compound_lt_of_w_lt zero_lt_one zero_lt_one hτ hp hw₁ hw

/-- Increasing the equilibrium window size $\mathsf{w}^*$ strictly decreases the TCP Illinois
small-buffer coupling strength $K_s$ at fixed edge-to-core loss ratio. -/
theorem couplingStrengthSmall_illinois_lt_of_w_lt
    {α_max τ p_edge p_core w₁ w₂ : ℝ}
    (hα : 0 < α_max) (hτ : 0 < τ) (hp : 0 ≤ p_edge / p_core)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (illinoisWindowInc α_max w₂) τ p_edge p_core <
      couplingStrengthSmall (illinoisWindowInc α_max w₁) τ p_edge p_core := by
  rw [← couplingStrengthSmall_compound_zero_eq_illinois,
    ← couplingStrengthSmall_compound_zero_eq_illinois]
  exact couplingStrengthSmall_compound_lt_of_w_lt hα zero_lt_one hτ hp hw₁ hw

/-- For fixed equilibrium window and loss ratio, increasing the round-trip time $\tau$ strictly
decreases the Compound TCP small-buffer coupling strength $K_s$. -/
theorem couplingStrengthSmall_compound_lt_of_tau_lt
    {α k τ₁ τ₂ p_edge p_core w_eq : ℝ}
    (hα : 0 < α) (hw : 0 < w_eq) (hp : 0 ≤ p_edge / p_core)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (compoundWindowInc α k w_eq) τ₂ p_edge p_core <
      couplingStrengthSmall (compoundWindowInc α k w_eq) τ₁ p_edge p_core := by
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def]
  have hinc : 0 < compoundWindowInc α k w_eq := by
    rw [compoundWindowInc_def]
    exact mul_pos hα (Real.rpow_pos_of_pos hw (k - 1))
  have h1p : 0 < 1 + p_edge / p_core := by linarith
  exact div_lt_div_of_pos_left hinc (mul_pos hτ₁ h1p) (mul_lt_mul_of_pos_right hτ h1p)

/-- For fixed equilibrium window and loss ratio, increasing the round-trip time $\tau$ strictly
decreases the TCP Reno small-buffer coupling strength $K_s$. -/
theorem couplingStrengthSmall_reno_lt_of_tau_lt
    {τ₁ τ₂ p_edge p_core w_eq : ℝ}
    (hw : 0 < w_eq) (hp : 0 ≤ p_edge / p_core) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (renoWindowInc w_eq) τ₂ p_edge p_core <
      couplingStrengthSmall (renoWindowInc w_eq) τ₁ p_edge p_core := by
  rw [← couplingStrengthSmall_compound_one_zero_eq_reno,
    ← couplingStrengthSmall_compound_one_zero_eq_reno]
  exact couplingStrengthSmall_compound_lt_of_tau_lt zero_lt_one hw hp hτ₁ hτ

/-- For fixed equilibrium window and loss ratio, increasing the round-trip time $\tau$ strictly
decreases the TCP Illinois small-buffer coupling strength $K_s$. -/
theorem couplingStrengthSmall_illinois_lt_of_tau_lt
    {α_max τ₁ τ₂ p_edge p_core w_eq : ℝ}
    (hα : 0 < α_max) (hw : 0 < w_eq) (hp : 0 ≤ p_edge / p_core)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ₂ p_edge p_core <
      couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ₁ p_edge p_core := by
  rw [← couplingStrengthSmall_compound_zero_eq_illinois,
    ← couplingStrengthSmall_compound_zero_eq_illinois]
  exact couplingStrengthSmall_compound_lt_of_tau_lt hα hw hp hτ₁ hτ

/-- For $k = 1$, the Compound TCP window increase function $i(\mathsf{w}^*) = \alpha$ is
independent of the equilibrium window size $\mathsf{w}^*$. -/
@[simp]
theorem compoundWindowInc_one (α w_eq : ℝ) :
    compoundWindowInc α 1 w_eq = α := by
  rw [compoundWindowInc_def, sub_self, Real.rpow_zero, mul_one]

/-- For $k = 1$, the Compound TCP small-buffer coupling strength simplifies to
$$K_s = \frac{\alpha}
{\tau \bigl(1 + p(\mathsf{w}^*)/p_{\mathrm{core}}(\mathsf{w}^*, \mathsf{w}^*)\bigr)}.$$ -/
theorem couplingStrengthSmall_compound_one
    (α τ p_edge p_core w_eq : ℝ) :
    couplingStrengthSmall (compoundWindowInc α 1 w_eq) τ p_edge p_core =
      α / (τ * (1 + p_edge / p_core)) := by
  rw [compoundWindowInc_one, couplingStrengthSmall_def]

/-! ### Loss-Substituted Small-Buffer Comparative Statics -/

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the equilibrium window $\mathsf{w}^*$ strictly
decreases the Compound TCP coupling strength $K_s$ whenever $k < 1$. -/
theorem couplingStrengthSmall_compound_substituted_lt_of_w_lt
    {α k c' cTilde τ b n_e B n_c w₁ w₂ : ℝ}
    (hα : 0 < α) (hk : k < 1) (hc' : 0 < c') (hcTilde : 0 < cTilde)
    (hτ : 0 < τ) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (compoundWindowInc α k w₂) τ
        (edgeLossSmallBursty c' τ b n_e w₂)
        (coreLossSmallBursty cTilde B n_c τ τ w₂ w₂) <
      couplingStrengthSmall (compoundWindowInc α k w₁) τ
        (edgeLossSmallBursty c' τ b n_e w₁)
        (coreLossSmallBursty cTilde B n_c τ τ w₁ w₁) := by
  have hw₂ : 0 < w₂ := lt_trans hw₁ hw
  set R : ℝ := (n_c / n_e) * (cTilde / (2 * c')) ^ (b / n_e)
  have hR_nonneg : 0 ≤ R / 1 := by
    rw [div_one]
    exact mul_nonneg (div_pos hnc hne).le
      (Real.rpow_pos_of_pos (div_pos hcTilde (mul_pos two_pos hc')) _).le
  have h1 := edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau hc' hcTilde hτ hw₁ hB
  have h2 := edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau hc' hcTilde hτ hw₂ hB
  have hlt := couplingStrengthSmall_compound_lt_of_w_lt hα hk hτ hR_nonneg hw₁ hw
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def, div_one] at hlt
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def, h1, h2]
  exact hlt

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the equilibrium window $\mathsf{w}^*$ strictly
decreases the TCP Reno coupling strength $K_s$. -/
theorem couplingStrengthSmall_reno_substituted_lt_of_w_lt
    {c' cTilde τ b n_e B n_c w₁ w₂ : ℝ}
    (hc' : 0 < c') (hcTilde : 0 < cTilde) (hτ : 0 < τ) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (renoWindowInc w₂) τ
        (edgeLossSmallBursty c' τ b n_e w₂)
        (coreLossSmallBursty cTilde B n_c τ τ w₂ w₂) <
      couplingStrengthSmall (renoWindowInc w₁) τ
        (edgeLossSmallBursty c' τ b n_e w₁)
        (coreLossSmallBursty cTilde B n_c τ τ w₁ w₁) := by
  rw [← couplingStrengthSmall_compound_one_zero_eq_reno,
    ← couplingStrengthSmall_compound_one_zero_eq_reno]
  exact couplingStrengthSmall_compound_substituted_lt_of_w_lt zero_lt_one zero_lt_one
    hc' hcTilde hτ hne hnc hB hw₁ hw

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the equilibrium window $\mathsf{w}^*$ strictly
decreases the TCP Illinois coupling strength $K_s$. -/
theorem couplingStrengthSmall_illinois_substituted_lt_of_w_lt
    {α_max c' cTilde τ b n_e B n_c w₁ w₂ : ℝ}
    (hα : 0 < α_max) (hc' : 0 < c') (hcTilde : 0 < cTilde)
    (hτ : 0 < τ) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    couplingStrengthSmall (illinoisWindowInc α_max w₂) τ
        (edgeLossSmallBursty c' τ b n_e w₂)
        (coreLossSmallBursty cTilde B n_c τ τ w₂ w₂) <
      couplingStrengthSmall (illinoisWindowInc α_max w₁) τ
        (edgeLossSmallBursty c' τ b n_e w₁)
        (coreLossSmallBursty cTilde B n_c τ τ w₁ w₁) := by
  rw [← couplingStrengthSmall_compound_zero_eq_illinois,
    ← couplingStrengthSmall_compound_zero_eq_illinois]
  exact couplingStrengthSmall_compound_substituted_lt_of_w_lt hα zero_lt_one
    hc' hcTilde hτ hne hnc hB hw₁ hw

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the round-trip delay $\tau$ strictly decreases
the Compound TCP coupling strength $K_s$ for every exponent $k$. -/
theorem couplingStrengthSmall_compound_substituted_lt_of_tau_lt
    {α k c' cTilde b n_e B n_c w_eq τ₁ τ₂ : ℝ}
    (hα : 0 < α) (hc' : 0 < c') (hcTilde : 0 < cTilde)
    (hw : 0 < w_eq) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (compoundWindowInc α k w_eq) τ₂
        (edgeLossSmallBursty c' τ₂ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₂ τ₂ w_eq w_eq) <
      couplingStrengthSmall (compoundWindowInc α k w_eq) τ₁
        (edgeLossSmallBursty c' τ₁ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₁ τ₁ w_eq w_eq) := by
  have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ
  set R : ℝ := (n_c / n_e) * (cTilde / (2 * c')) ^ (b / n_e)
  have hR_nonneg : 0 ≤ R / 1 := by
    rw [div_one]
    exact mul_nonneg (div_pos hnc hne).le
      (Real.rpow_pos_of_pos (div_pos hcTilde (mul_pos two_pos hc')) _).le
  have h1 := edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau hc' hcTilde hτ₁ hw hB
  have h2 := edgeLossSmallBursty_div_coreLossSmallBursty_indep_of_w_and_tau hc' hcTilde hτ₂ hw hB
  have hlt := couplingStrengthSmall_compound_lt_of_tau_lt (k := k) hα hw hR_nonneg hτ₁ hτ
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def, div_one] at hlt
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def, h1, h2]
  exact hlt

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the round-trip delay $\tau$ strictly decreases
the TCP Reno coupling strength $K_s$. -/
theorem couplingStrengthSmall_reno_substituted_lt_of_tau_lt
    {c' cTilde b n_e B n_c w_eq τ₁ τ₂ : ℝ}
    (hc' : 0 < c') (hcTilde : 0 < cTilde) (hw : 0 < w_eq) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (renoWindowInc w_eq) τ₂
        (edgeLossSmallBursty c' τ₂ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₂ τ₂ w_eq w_eq) <
      couplingStrengthSmall (renoWindowInc w_eq) τ₁
        (edgeLossSmallBursty c' τ₁ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₁ τ₁ w_eq w_eq) := by
  rw [← couplingStrengthSmall_compound_one_zero_eq_reno,
    ← couplingStrengthSmall_compound_one_zero_eq_reno]
  exact couplingStrengthSmall_compound_substituted_lt_of_tau_lt zero_lt_one
    hc' hcTilde hw hne hnc hB hτ₁ hτ

/-- With the small-buffer edge and core packet loss functions substituted and matched normalized
buffer exponents $b / n_e = B / n_c$, increasing the round-trip delay $\tau$ strictly decreases
the TCP Illinois coupling strength $K_s$. -/
theorem couplingStrengthSmall_illinois_substituted_lt_of_tau_lt
    {α_max c' cTilde b n_e B n_c w_eq τ₁ τ₂ : ℝ}
    (hα : 0 < α_max) (hc' : 0 < c') (hcTilde : 0 < cTilde)
    (hw : 0 < w_eq) (hne : 0 < n_e) (hnc : 0 < n_c)
    (hB : b / n_e = B / n_c) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ₂
        (edgeLossSmallBursty c' τ₂ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₂ τ₂ w_eq w_eq) <
      couplingStrengthSmall (illinoisWindowInc α_max w_eq) τ₁
        (edgeLossSmallBursty c' τ₁ b n_e w_eq)
        (coreLossSmallBursty cTilde B n_c τ₁ τ₁ w_eq w_eq) := by
  rw [← couplingStrengthSmall_compound_zero_eq_illinois,
    ← couplingStrengthSmall_compound_zero_eq_illinois]
  exact couplingStrengthSmall_compound_substituted_lt_of_tau_lt hα
    hc' hcTilde hw hne hnc hB hτ₁ hτ

/-- In the congested-core regime ($\widetilde{C}\tau < 2\mathsf{w}^*$) with positive burstiness
$n_c > 0$, increasing the core Drop-Tail buffer size $B$ strictly increases the core loss model
$p_c(\mathsf{w}^*, \mathsf{w}^*)$ and therefore strictly increases the small-buffer coupling
strength $K_s$. -/
theorem couplingStrengthSmall_lt_of_B_lt_of_core_congested
    {inc_eq τ p_edge cTilde n_c w B₁ B₂ : ℝ}
    (hinc : 0 < inc_eq) (hτ : 0 < τ) (hp : 0 < p_edge)
    (hcTilde : 0 < cTilde) (hnc : 0 < n_c)
    (hcong : cTilde * τ < 2 * w) (hB : B₁ < B₂) :
    couplingStrengthSmall inc_eq τ p_edge
        (coreLossSmallBursty cTilde B₁ n_c τ τ w w) <
      couplingStrengthSmall inc_eq τ p_edge
        (coreLossSmallBursty cTilde B₂ n_c τ τ w w) := by
  have hbase_eq : (w / τ + w / τ) / cTilde = (2 * w) / (cTilde * τ) := by
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hc_ne : cTilde ≠ 0 := hcTilde.ne'
    field_simp
    ring
  have hbase_gt : 1 < (w / τ + w / τ) / cTilde := by
    rw [hbase_eq]
    exact (one_lt_div (mul_pos hcTilde hτ)).mpr hcong
  have hbase_pos : 0 < (w / τ + w / τ) / cTilde := lt_trans zero_lt_one hbase_gt
  have hrpow_lt :
      ((w / τ + w / τ) / cTilde) ^ (B₁ / n_c) <
        ((w / τ + w / τ) / cTilde) ^ (B₂ / n_c) :=
    Real.rpow_lt_rpow_of_exponent_lt hbase_gt (div_lt_div_of_pos_right hB hnc)
  have hpc1_pos : 0 < coreLossSmallBursty cTilde B₁ n_c τ τ w w := by
    rw [coreLossSmallBursty_def]
    exact mul_pos (one_div_pos.mpr hnc) (Real.rpow_pos_of_pos hbase_pos _)
  have hpc_lt :
      coreLossSmallBursty cTilde B₁ n_c τ τ w w <
        coreLossSmallBursty cTilde B₂ n_c τ τ w w := by
    rw [coreLossSmallBursty_def, coreLossSmallBursty_def]
    exact mul_lt_mul_of_pos_left hrpow_lt (one_div_pos.mpr hnc)
  have hpc2_pos : 0 < coreLossSmallBursty cTilde B₂ n_c τ τ w w := lt_trans hpc1_pos hpc_lt
  have hratio_lt :
      p_edge / coreLossSmallBursty cTilde B₂ n_c τ τ w w <
        p_edge / coreLossSmallBursty cTilde B₁ n_c τ τ w w :=
    div_lt_div_of_pos_left hp hpc1_pos hpc_lt
  have hden2_pos : 0 < τ * (1 + p_edge / coreLossSmallBursty cTilde B₂ n_c τ τ w w) :=
    mul_pos hτ (add_pos zero_lt_one (div_pos hp hpc2_pos))
  have hden_lt :
      τ * (1 + p_edge / coreLossSmallBursty cTilde B₂ n_c τ τ w w) <
        τ * (1 + p_edge / coreLossSmallBursty cTilde B₁ n_c τ τ w w) :=
    mul_lt_mul_of_pos_left (by linarith) hτ
  rw [couplingStrengthSmall_def, couplingStrengthSmall_def]
  exact div_lt_div_of_pos_left hinc hden2_pos hden_lt

/-- In the congested-core regime ($\widetilde{C}\tau < 2\mathsf{w}^*$) with positive buffer size
$0 < B_1 < B_2$, increasing $B$ strictly increases the effective small-buffer phase-coupling
coefficient $(B / (2 n_c)) K_s$. -/
theorem effectiveCouplingSmall_lt_of_B_lt_of_core_congested
    {inc_eq τ p_edge cTilde n_c w B₁ B₂ : ℝ}
    (hinc : 0 < inc_eq) (hτ : 0 < τ) (hp : 0 < p_edge)
    (hcTilde : 0 < cTilde) (hnc : 0 < n_c)
    (hcong : cTilde * τ < 2 * w) (hB₁ : 0 < B₁) (hB : B₁ < B₂) :
    (B₁ / (2 * n_c)) *
        couplingStrengthSmall inc_eq τ p_edge
          (coreLossSmallBursty cTilde B₁ n_c τ τ w w) <
      (B₂ / (2 * n_c)) *
        couplingStrengthSmall inc_eq τ p_edge
          (coreLossSmallBursty cTilde B₂ n_c τ τ w w) := by
  have hK_lt :=
    couplingStrengthSmall_lt_of_B_lt_of_core_congested hinc hτ hp hcTilde hnc hcong hB
  have hbase_pos : 0 < (w / τ + w / τ) / cTilde := by
    have hw : 0 < w := by linarith [mul_pos hcTilde hτ]
    exact div_pos (add_pos (div_pos hw hτ) (div_pos hw hτ)) hcTilde
  have hpc1_pos : 0 < coreLossSmallBursty cTilde B₁ n_c τ τ w w := by
    rw [coreLossSmallBursty_def]
    exact mul_pos (one_div_pos.mpr hnc) (Real.rpow_pos_of_pos hbase_pos _)
  have hK1_pos :
      0 < couplingStrengthSmall inc_eq τ p_edge (coreLossSmallBursty cTilde B₁ n_c τ τ w w) :=
    couplingStrengthSmall_pos hinc hτ hp.le hpc1_pos
  have hcoef_pos : 0 < B₁ / (2 * n_c) := div_pos hB₁ (mul_pos two_pos hnc)
  have hcoef_lt : B₁ / (2 * n_c) < B₂ / (2 * n_c) :=
    div_lt_div_of_pos_right hB (mul_pos two_pos hnc)
  exact mul_lt_mul'' hcoef_lt hK_lt hcoef_pos.le hK1_pos.le

/-- Compound TCP specialization of core-buffer monotonicity: in the congested-core regime
($\widetilde{C}\tau < 2\mathsf{w}^*$), increasing $B$ strictly increases the loss-substituted
small-buffer coupling strength $K_s$. -/
theorem couplingStrengthSmall_compound_substituted_lt_of_B_lt
    {α k c' cTilde τ b n_e n_c w B₁ B₂ : ℝ}
    (hα : 0 < α) (hc' : 0 < c') (hcTilde : 0 < cTilde) (hτ : 0 < τ)
    (hne : 0 < n_e) (hnc : 0 < n_c) (hcong : cTilde * τ < 2 * w) (hB : B₁ < B₂) :
    couplingStrengthSmall (compoundWindowInc α k w) τ
        (edgeLossSmallBursty c' τ b n_e w)
        (coreLossSmallBursty cTilde B₁ n_c τ τ w w) <
      couplingStrengthSmall (compoundWindowInc α k w) τ
        (edgeLossSmallBursty c' τ b n_e w)
        (coreLossSmallBursty cTilde B₂ n_c τ τ w w) := by
  have hw : 0 < w := by linarith [mul_pos hcTilde hτ]
  have hinc : 0 < compoundWindowInc α k w := by
    rw [compoundWindowInc_def]
    exact mul_pos hα (Real.rpow_pos_of_pos hw (k - 1))
  have hp : 0 < edgeLossSmallBursty c' τ b n_e w := by
    rw [edgeLossSmallBursty_def]
    exact mul_pos (one_div_pos.mpr hne) (Real.rpow_pos_of_pos (div_pos hw (mul_pos hc' hτ)) _)
  exact couplingStrengthSmall_lt_of_B_lt_of_core_congested hinc hτ hp hcTilde hnc hcong hB

/-! ### Intermediate-Buffer Capacity Scaling -/

/-- The Compound TCP smooth-traffic intermediate-buffer coupling strength $K_i$ is homogeneous of
degree $1$ in the core link capacity $\widetilde{C}$. -/
theorem compoundCouplingStrengthInterSmooth_scale_cTilde
    (a α β k cTilde w_eq : ℝ) :
    compoundCouplingStrengthInterSmooth α β k (a * cTilde) w_eq =
      a * compoundCouplingStrengthInterSmooth α β k cTilde w_eq := by
  rw [compoundCouplingStrengthInterSmooth_def, compoundCouplingStrengthInterSmooth_def]
  ring

/-- Increasing the core link capacity $\widetilde{C}$ strictly increases the Compound TCP
intermediate-buffer coupling strength $K_i$. -/
theorem compoundCouplingStrengthInterSmooth_lt_of_cTilde_lt
    {α β k cTilde₁ cTilde₂ w_eq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w_eq) (hc : cTilde₁ < cTilde₂) :
    compoundCouplingStrengthInterSmooth α β k cTilde₁ w_eq <
      compoundCouplingStrengthInterSmooth α β k cTilde₂ w_eq := by
  rw [compoundCouplingStrengthInterSmooth_def, compoundCouplingStrengthInterSmooth_def]
  have hfactor : 0 < α * w_eq ^ (k - 2) + β :=
    add_pos (mul_pos hα (Real.rpow_pos_of_pos hw (k - 2))) hβ
  exact mul_lt_mul_of_pos_left (by linarith) hfactor

/-- The TCP Reno smooth-traffic intermediate-buffer coupling strength $K_i$ is homogeneous of
degree $1$ in the core link capacity $\widetilde{C}$. -/
theorem renoCouplingStrengthInterSmooth_scale_cTilde
    (a cTilde w_eq : ℝ) :
    renoCouplingStrengthInterSmooth (a * cTilde) w_eq =
      a * renoCouplingStrengthInterSmooth cTilde w_eq := by
  rw [renoCouplingStrengthInterSmooth_def, renoCouplingStrengthInterSmooth_def]
  ring

/-- Increasing the core link capacity $\widetilde{C}$ strictly increases the TCP Reno
intermediate-buffer coupling strength $K_i$. -/
theorem renoCouplingStrengthInterSmooth_lt_of_cTilde_lt
    {cTilde₁ cTilde₂ w_eq : ℝ}
    (hw : 0 < w_eq) (hc : cTilde₁ < cTilde₂) :
    renoCouplingStrengthInterSmooth cTilde₁ w_eq <
      renoCouplingStrengthInterSmooth cTilde₂ w_eq := by
  rw [renoCouplingStrengthInterSmooth_def, renoCouplingStrengthInterSmooth_def]
  have hfactor : 0 < 2 / w_eq ^ 2 + 1 :=
    add_pos (div_pos two_pos (sq_pos_of_pos hw)) zero_lt_one
  exact mul_lt_mul_of_pos_left (by linarith) hfactor

/-- The TCP Illinois smooth-traffic intermediate-buffer coupling strength $K_i$ is homogeneous of
degree $1$ in the core link capacity $\widetilde{C}$. -/
theorem illinoisCouplingStrengthInterSmooth_scale_cTilde
    (a α_max β_min cTilde w_eq : ℝ) :
    illinoisCouplingStrengthInterSmooth α_max β_min (a * cTilde) w_eq =
      a * illinoisCouplingStrengthInterSmooth α_max β_min cTilde w_eq := by
  rw [illinoisCouplingStrengthInterSmooth_def, illinoisCouplingStrengthInterSmooth_def]
  ring

/-- Increasing the core link capacity $\widetilde{C}$ strictly increases the TCP Illinois
intermediate-buffer coupling strength $K_i$. -/
theorem illinoisCouplingStrengthInterSmooth_lt_of_cTilde_lt
    {α_max β_min cTilde₁ cTilde₂ w_eq : ℝ}
    (hα : 0 < α_max) (hβ : 0 < β_min) (hw : 0 < w_eq) (hc : cTilde₁ < cTilde₂) :
    illinoisCouplingStrengthInterSmooth α_max β_min cTilde₁ w_eq <
      illinoisCouplingStrengthInterSmooth α_max β_min cTilde₂ w_eq := by
  rw [illinoisCouplingStrengthInterSmooth_def, illinoisCouplingStrengthInterSmooth_def]
  have hfactor : 0 < α_max / w_eq ^ 2 + β_min :=
    add_pos (div_pos hα (sq_pos_of_pos hw)) hβ
  exact mul_lt_mul_of_pos_left (by linarith) hfactor

/-! ### Simulation Topology, Buffer Dimensioning, and Frequency Monotonicity -/

/-- Simulation edge-router link capacity $C_{\mathrm{edge}} = 100$ Mbps in the baseline scenario.
-/
def simEdgeCapacity : ℝ := 100

/-- Definitional unfolding of `simEdgeCapacity`. -/
theorem simEdgeCapacity_def : simEdgeCapacity = 100 := by rfl

/-- Simulation core-router link capacity $C_{\mathrm{core}} = 197$ Mbps in the baseline scenario.
-/
def simCoreCapacity : ℝ := 197

/-- Definitional unfolding of `simCoreCapacity`. -/
theorem simCoreCapacity_def : simCoreCapacity = 197 := by rfl

/-- Simulation cross-traffic router link capacity $C_{\mathrm{ct}} = 10$ Mbps. -/
def simCrossTrafficCapacity : ℝ := 10

/-- Definitional unfolding of `simCrossTrafficCapacity`. -/
theorem simCrossTrafficCapacity_def : simCrossTrafficCapacity = 10 := by rfl

/-- The baseline simulation core-router capacity ($197$ Mbps) is strictly less than the sum of the
two feeding edge-router capacities ($100 + 100 = 200$ Mbps), creating a core bottleneck. -/
theorem simCoreCapacity_lt_edge_sum :
    simCoreCapacity < simEdgeCapacity + simEdgeCapacity := by
  rw [simCoreCapacity_def, simEdgeCapacity_def]
  norm_num

/-- High-capacity intermediate-buffer simulation edge-router link capacity
$C_{\mathrm{edge}}^{\mathrm{high}} = 200$ Mbps. -/
def simEdgeCapacityHigh : ℝ := 200

/-- Definitional unfolding of `simEdgeCapacityHigh`. -/
theorem simEdgeCapacityHigh_def : simEdgeCapacityHigh = 200 := by rfl

/-- High-capacity intermediate-buffer simulation core-router link capacity
$C_{\mathrm{core}}^{\mathrm{high}} = 395$ Mbps. -/
def simCoreCapacityHigh : ℝ := 395

/-- Definitional unfolding of `simCoreCapacityHigh`. -/
theorem simCoreCapacityHigh_def : simCoreCapacityHigh = 395 := by rfl

/-- The high-capacity simulation core-router capacity ($395$ Mbps) is strictly less than the sum
of the two feeding edge-router capacities ($200 + 200 = 400$ Mbps), maintaining a core bottleneck.
-/
theorem simCoreCapacityHigh_lt_edge_sum :
    simCoreCapacityHigh < simEdgeCapacityHigh + simEdgeCapacityHigh := by
  rw [simCoreCapacityHigh_def, simEdgeCapacityHigh_def]
  norm_num

/-- Core-to-edge link capacity ratio $1.97$ used to keep both edge routers and the shared core
router simultaneously bottlenecked across varying link capacities $C$. -/
def simCoreCapacityRatio : ℝ := 1.97

/-- Definitional unfolding of `simCoreCapacityRatio`. -/
theorem simCoreCapacityRatio_def : simCoreCapacityRatio = 1.97 := by rfl

/-- For any positive edge link capacity $C > 0$, choosing core capacity $1.97 C$ keeps the shared
core router strictly below the combined capacity $C + C$ of the two feeding edge routers. -/
theorem simCoreCapacityRatio_mul_lt_edge_sum {C : ℝ} (hC : 0 < C) :
    simCoreCapacityRatio * C < C + C := by
  rw [simCoreCapacityRatio_def]
  linarith

/-- Number of long-lived TCP flows per edge router in the smooth-traffic simulation scenario
($N_{\mathrm{smooth}} = 60$). -/
def simSmoothFlows : ℝ := 60

/-- Definitional unfolding of `simSmoothFlows`. -/
theorem simSmoothFlows_def : simSmoothFlows = 60 := by rfl

/-- Per-flow access-link rate in the smooth-traffic simulation scenario ($2$ Mbps). -/
def simSmoothAccessRate : ℝ := 2

/-- Definitional unfolding of `simSmoothAccessRate`. -/
theorem simSmoothAccessRate_def : simSmoothAccessRate = 2 := by rfl

/-- Number of long-lived TCP flows per edge router in the bursty-traffic simulation scenario
($N_{\mathrm{bursty}} = 20$). -/
def simBurstyFlows : ℝ := 20

/-- Definitional unfolding of `simBurstyFlows`. -/
theorem simBurstyFlows_def : simBurstyFlows = 20 := by rfl

/-- Per-flow access-link rate in the bursty-traffic simulation scenario ($6$ Mbps). -/
def simBurstyAccessRate : ℝ := 6

/-- Definitional unfolding of `simBurstyAccessRate`. -/
theorem simBurstyAccessRate_def : simBurstyAccessRate = 6 := by rfl

/-- The smooth-traffic simulation scenario ($60 \times 2 = 120$ Mbps) and the bursty-traffic
simulation scenario ($20 \times 6 = 120$ Mbps) maintain identical aggregate offered load per edge
router. -/
theorem simSmoothOfferedLoad_eq_simBurstyOfferedLoad :
    simSmoothFlows * simSmoothAccessRate = simBurstyFlows * simBurstyAccessRate := by
  rw [simSmoothFlows_def, simSmoothAccessRate_def, simBurstyFlows_def, simBurstyAccessRate_def]
  norm_num

/-- The intermediate-buffer dimensioning rule $B = c\,\overline{\mathrm{RTT}} / \sqrt{N}$ scales
linearly with the router link capacity $c$. -/
theorem intermediateBufferSize_scale_capacity (a c rttBar N : ℝ) :
    intermediateBufferSize (a * c) rttBar N = a * intermediateBufferSize c rttBar N := by
  rw [intermediateBufferSize_def, intermediateBufferSize_def]
  ring

/-- Increasing the router link capacity $c$ strictly increases the prescribed intermediate buffer
size $B = c\,\overline{\mathrm{RTT}} / \sqrt{N}$ whenever $\overline{\mathrm{RTT}} > 0$ and
$N > 0$. -/
theorem intermediateBufferSize_lt_of_capacity_lt
    {c₁ c₂ rttBar N : ℝ} (hc : c₁ < c₂) (hrtt : 0 < rttBar) (hN : 0 < N) :
    intermediateBufferSize c₁ rttBar N < intermediateBufferSize c₂ rttBar N := by
  rw [intermediateBufferSize_def, intermediateBufferSize_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc hrtt) (Real.sqrt_pos.mpr hN)

/-- Increasing the round-trip time $\tau$ strictly decreases the small-buffer intrinsic oscillation
frequency whenever $i(\mathsf{w}^*) > 0$ and $(g(\mathsf{w}^*))^2 < (b / n)^2$. -/
theorem intrinsicFreqSmall_lt_of_tau_lt
    {inc dec : ℝ → ℝ} {τ₁ τ₂ b n w_eq : ℝ}
    (hinc : 0 < inc w_eq) (hrad : (tcpElasticityG inc dec w_eq) ^ 2 < (b / n) ^ 2)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    intrinsicFreqSmall inc dec τ₂ b n w_eq < intrinsicFreqSmall inc dec τ₁ b n w_eq := by
  rw [intrinsicFreqSmall_def, intrinsicFreqSmall_def]
  have hsqrt : 0 < Real.sqrt ((b / n) ^ 2 - (tcpElasticityG inc dec w_eq) ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hrad)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hinc hτ₁ hτ) hsqrt

/-- Increasing the round-trip time $\tau$ strictly decreases the Compound TCP smooth-traffic
intermediate-buffer intrinsic oscillation frequency whenever $\beta > 0$, $\mathsf{w}^* > 0$, and
$(k - 2)^2 p_{\mathrm{eq}}^2 < 1$. -/
theorem compoundIntrinsicFreqInterSmooth_lt_of_tau_lt
    {β k τ₁ τ₂ w_eq p_eq : ℝ}
    (hβ : 0 < β) (hw : 0 < w_eq) (hrad : (k - 2) ^ 2 * p_eq ^ 2 < 1)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    compoundIntrinsicFreqInterSmooth β k τ₂ w_eq p_eq <
      compoundIntrinsicFreqInterSmooth β k τ₁ w_eq p_eq := by
  rw [compoundIntrinsicFreqInterSmooth_def, compoundIntrinsicFreqInterSmooth_def]
  have hsqrt : 0 < Real.sqrt (1 - (k - 2) ^ 2 * p_eq ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hrad)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (mul_pos hβ hw) hτ₁ hτ) hsqrt

end Papers.arxiv_2303_10220
