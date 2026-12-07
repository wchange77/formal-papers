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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transport Protocols, Drop-Tail Edge Loss Models, and Elasticity Factors

Formalization of the Section 2 congestion control algorithms, Section 3 generalised TCP fluid
model, Table 1 window functions, Drop-Tail edge packet loss models, fluid equilibrium identities,
and elasticity factor evaluations from Nizar Malangadan, Gaurav Raina, and Debayani Ghosh,
*Synchronisation in TCP networks with Drop-Tail Queues* (`arXiv:2303.10220v1`,
`template.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Section 2 — Congestion Control Algorithms**: `posPart`, Compound TCP window/delay-window
  updates and defaults (`compoundSendingWindow`, `compoundBacklogDiff`, `compoundDwndNextNoLoss`,
  `compoundDwndNextLoss`, `compoundDwndNext`, `compoundDefaultAlpha`..`compoundDefaultZeta`),
  TCP Reno (`renoWindowNextAck`, `renoWindowNextLoss`, `renoWindowNext`), and TCP Illinois
  (`illinoisWindowNextAck`, `illinoisWindowNextLoss`, `illinoisWindowNext`,
  `illinoisWindowNext_eq_renoWindowNext`, `illinoisDefaultAlphaMax`, `illinoisDefaultBetaMin`).
- **Section 3 — Generalised TCP Fluid Model & Drop-Tail Loss Models**: `avgFlowRate`,
  `genTcpFluidRHS`, Table 1 window functions (`compoundWindowInc`, `compoundWindowDec`,
  `renoWindowInc`, `renoWindowDec`, `illinoisWindowInc`, `illinoisWindowDec`) with parameter
  reductions, small-buffer loss (`edgeLossSmallSmooth`, `edgeLossSmallBurstyVar`,
  `edgeLossSmallBursty`), and intermediate-buffer sizing and loss (`intermediateBufferSize`,
  `edgeLossInterSmooth`, `edgeLossInterBurstyVar`, `edgeLossInterBursty`).
- **Equilibrium & Elasticity Factor**: `IsTcpEquilibrium`, `loss_eq_of_isTcpEquilibrium`,
  `one_sub_loss_eq_of_isTcpEquilibrium`, `mul_lt_of_isTcpEquilibrium_edgeLossInterBursty`,
  `mul_lt_of_isTcpEquilibrium_edgeLossInterSmooth`, `tcpElasticityG`, and closed-form evaluations
  `tcpElasticityG_compound`, `tcpElasticityG_illinois`, and `tcpElasticityG_reno`.

## Source correspondence

- `section:TCPs`, `subsection:CTCPalgorithm`: `posPart`, `compoundSendingWindow`,
  `compoundBacklogDiff`, `compoundDwndNextNoLoss`, `compoundDwndNextLoss`, `compoundDwndNext`,
  `renoWindowNext`, `illinoisWindowNext`.
- `section:TCPFluidModel`, `subsection:FluidmodelGeneralisedTCP`, `eq:tcpeq`: `avgFlowRate`,
  `genTcpFluidRHS`.
- `table:windowfunctions`: `compoundWindowInc`, `compoundWindowDec`, `renoWindowInc`,
  `renoWindowDec`, `illinoisWindowInc`, `illinoisWindowDec`.
- `eq:edgeSmall`, `eq:edgeSmall_bursty`, `eq:edgeSmall_burstyconstant`: `edgeLossSmallSmooth`,
  `edgeLossSmallBurstyVar`, `edgeLossSmallBursty`.
- `eqn:edgeIntermediate`, `eqn:edgeIntermediate_bursty`, `eqn:edgeIntermediate_burstyconstant`:
  `intermediateBufferSize`, `edgeLossInterSmooth`, `edgeLossInterBurstyVar`,
  `edgeLossInterBursty`.
- `eq:GenTCPLinearSmallBuffer`, `eq:GenTCPLinInter`: `IsTcpEquilibrium`, `tcpElasticityG`,
  `tcpElasticityG_compound`, `tcpElasticityG_illinois`, `tcpElasticityG_reno`.
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

/-! ### Section 2: Transport Protocol Congestion Control Algorithms -/

/-- The positive part $(z)^+ = \max(z, 0)$ of a real number. -/
def posPart (z : ℝ) : ℝ := max z 0
theorem posPart_def (z : ℝ) : posPart z = max z 0 := by rfl

@[simp] theorem posPart_zero : posPart 0 = 0 := max_self 0

/-- The positive part of any real number is nonnegative. -/
theorem posPart_nonneg (z : ℝ) : 0 ≤ posPart z := le_max_right z 0

/-- Any real number is bounded above by its positive part. -/
theorem self_le_posPart (z : ℝ) : z ≤ posPart z := le_max_left z 0

/-- For a nonnegative real number $z \ge 0$, $(z)^+ = z$. -/
theorem posPart_of_nonneg {z : ℝ} (hz : 0 ≤ z) : posPart z = z := max_eq_left hz

/-- For a nonpositive real number $z \le 0$, $(z)^+ = 0$. -/
theorem posPart_of_nonpos {z : ℝ} (hz : z ≤ 0) : posPart z = 0 := max_eq_right hz

@[simp] theorem posPart_eq_zero_iff {z : ℝ} : posPart z = 0 ↔ z ≤ 0 := max_eq_right_iff

/-- Compound TCP sending window $\mathsf{w} = \min(\mathrm{cwnd} + \mathrm{dwnd}, \mathrm{awnd})$,
where $\mathrm{cwnd}$ is the loss window, $\mathrm{dwnd}$ is the delay window, and $\mathrm{awnd}$
is the advertised window bound. -/
def compoundSendingWindow (cwnd dwnd awnd : ℝ) : ℝ := min (cwnd + dwnd) awnd
theorem compoundSendingWindow_def (cwnd dwnd awnd : ℝ) :
    compoundSendingWindow cwnd dwnd awnd = min (cwnd + dwnd) awnd := by rfl

/-- The Compound TCP sending window is at most the advertised window $\mathrm{awnd}$. -/
theorem compoundSendingWindow_le_awnd (cwnd dwnd awnd : ℝ) :
    compoundSendingWindow cwnd dwnd awnd ≤ awnd := min_le_right (cwnd + dwnd) awnd

/-- The Compound TCP sending window is at most the sum $\mathrm{cwnd} + \mathrm{dwnd}$ of the loss
and delay windows. -/
theorem compoundSendingWindow_le_add (cwnd dwnd awnd : ℝ) :
    compoundSendingWindow cwnd dwnd awnd ≤ cwnd + dwnd := min_le_left (cwnd + dwnd) awnd

/-- Compound TCP estimated number of backlogged packets
$\mathrm{diff} = (\mathsf{w}/\mathrm{baseRTT} - \mathsf{w}/\mathrm{RTT})\,\mathrm{baseRTT}$. -/
def compoundBacklogDiff (w baseRTT rtt : ℝ) : ℝ := (w / baseRTT - w / rtt) * baseRTT
theorem compoundBacklogDiff_def (w baseRTT rtt : ℝ) :
    compoundBacklogDiff w baseRTT rtt = (w / baseRTT - w / rtt) * baseRTT := by rfl

@[simp] theorem compoundBacklogDiff_self (w rtt : ℝ) : compoundBacklogDiff w rtt rtt = 0 := by
  rw [compoundBacklogDiff_def, sub_self, zero_mul]

/-- When $\mathrm{baseRTT} \ne 0$, the Compound TCP backlog estimate simplifies to
$\mathrm{diff} = \mathsf{w}\,(1 - \mathrm{baseRTT}/\mathrm{RTT})$. -/
theorem compoundBacklogDiff_eq_mul_one_sub {w baseRTT rtt : ℝ} (h : baseRTT ≠ 0) :
    compoundBacklogDiff w baseRTT rtt = w * (1 - baseRTT / rtt) := by
  rw [compoundBacklogDiff_def, sub_mul, div_mul_cancel₀ w h]; ring

/-- When $\mathsf{w} \ge 0$ and $0 < \mathrm{baseRTT} \le \mathrm{RTT}$, the Compound TCP backlog
estimate $\mathrm{diff}$ is nonnegative. -/
theorem compoundBacklogDiff_nonneg {w baseRTT rtt : ℝ}
    (hw : 0 ≤ w) (hbase : 0 < baseRTT) (hrtt : baseRTT ≤ rtt) :
    0 ≤ compoundBacklogDiff w baseRTT rtt := by
  have hrtt_pos : 0 < rtt := lt_of_lt_of_le hbase hrtt
  rw [compoundBacklogDiff_eq_mul_one_sub hbase.ne']
  exact mul_nonneg hw (sub_nonneg.mpr ((div_le_one hrtt_pos).mpr hrtt))

/-- Compound TCP delay-window update in the absence of packet loss:
$\mathrm{dwnd}(t+1) = \mathrm{dwnd}(t) + (\alpha \mathsf{w}(t)^k - 1)^+$ if $\mathrm{diff} < \gamma$
and $(\mathrm{dwnd}(t) - \zeta\,\mathrm{diff})^+$ if $\mathrm{diff} \ge \gamma$. -/
def compoundDwndNextNoLoss (α k γ ζ w dwnd diff : ℝ) : ℝ :=
  if diff < γ then dwnd + posPart (α * w ^ k - 1) else posPart (dwnd - ζ * diff)
theorem compoundDwndNextNoLoss_def (α k γ ζ w dwnd diff : ℝ) :
    compoundDwndNextNoLoss α k γ ζ w dwnd diff =
      if diff < γ then dwnd + posPart (α * w ^ k - 1) else posPart (dwnd - ζ * diff) := by rfl

@[simp] theorem compoundDwndNextNoLoss_of_lt {α k γ ζ w dwnd diff : ℝ} (h : diff < γ) :
    compoundDwndNextNoLoss α k γ ζ w dwnd diff = dwnd + posPart (α * w ^ k - 1) := by
  rw [compoundDwndNextNoLoss_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

@[simp] theorem compoundDwndNextNoLoss_of_le {α k γ ζ w dwnd diff : ℝ} (h : γ ≤ diff) :
    compoundDwndNextNoLoss α k γ ζ w dwnd diff = posPart (dwnd - ζ * diff) := by
  rw [compoundDwndNextNoLoss_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)]

/-- Compound TCP delay-window update upon packet loss detection:
$\mathrm{dwnd}(t+1) = (\mathsf{w}(t)(1 - \beta) - \mathrm{cwnd}/2)^+$. -/
def compoundDwndNextLoss (β w cwnd : ℝ) : ℝ := posPart (w * (1 - β) - cwnd / 2)
theorem compoundDwndNextLoss_def (β w cwnd : ℝ) :
    compoundDwndNextLoss β w cwnd = posPart (w * (1 - β) - cwnd / 2) := by rfl

/-- The Compound TCP delay window after a packet loss is always nonnegative. -/
theorem compoundDwndNextLoss_nonneg (β w cwnd : ℝ) : 0 ≤ compoundDwndNextLoss β w cwnd :=
  posPart_nonneg _

/-- Unified Compound TCP delay-window update dispatching on whether a packet loss is detected. -/
def compoundDwndNext (loss : Bool) (α β k γ ζ w cwnd dwnd diff : ℝ) : ℝ :=
  if loss then compoundDwndNextLoss β w cwnd else compoundDwndNextNoLoss α k γ ζ w dwnd diff
theorem compoundDwndNext_def (loss : Bool) (α β k γ ζ w cwnd dwnd diff : ℝ) :
    compoundDwndNext loss α β k γ ζ w cwnd dwnd diff =
      if loss then compoundDwndNextLoss β w cwnd
      else compoundDwndNextNoLoss α k γ ζ w dwnd diff := by rfl

@[simp] theorem compoundDwndNext_true (α β k γ ζ w cwnd dwnd diff : ℝ) :
    compoundDwndNext true α β k γ ζ w cwnd dwnd diff = compoundDwndNextLoss β w cwnd := by rfl

@[simp] theorem compoundDwndNext_false (α β k γ ζ w cwnd dwnd diff : ℝ) :
    compoundDwndNext false α β k γ ζ w cwnd dwnd diff =
      compoundDwndNextNoLoss α k γ ζ w dwnd diff := by rfl

/-- Default Compound TCP scalability parameter $\alpha = 0.125 = 1/8$. -/
def compoundDefaultAlpha : ℝ := 0.125
theorem compoundDefaultAlpha_def : compoundDefaultAlpha = 0.125 := by rfl

/-- The default Compound TCP parameter $\alpha$ is positive. -/
theorem compoundDefaultAlpha_pos : 0 < compoundDefaultAlpha := by
  rw [compoundDefaultAlpha_def]; norm_num

/-- Default Compound TCP smoothness parameter $\beta = 0.5 = 1/2$. -/
def compoundDefaultBeta : ℝ := 0.5
theorem compoundDefaultBeta_def : compoundDefaultBeta = 0.5 := by rfl

/-- The default Compound TCP parameter $\beta$ is positive. -/
theorem compoundDefaultBeta_pos : 0 < compoundDefaultBeta := by
  rw [compoundDefaultBeta_def]; norm_num

/-- The default Compound TCP parameter $\beta$ is strictly less than $1$. -/
theorem compoundDefaultBeta_lt_one : compoundDefaultBeta < 1 := by
  rw [compoundDefaultBeta_def]; norm_num

/-- Default Compound TCP responsiveness exponent $k = 0.75 = 3/4$. -/
def compoundDefaultK : ℝ := 0.75
theorem compoundDefaultK_def : compoundDefaultK = 0.75 := by rfl

/-- The default Compound TCP exponent $k$ is positive. -/
theorem compoundDefaultK_pos : 0 < compoundDefaultK := by
  rw [compoundDefaultK_def]; norm_num

/-- The default Compound TCP exponent $k$ is strictly less than $1$. -/
theorem compoundDefaultK_lt_one : compoundDefaultK < 1 := by
  rw [compoundDefaultK_def]; norm_num

/-- Default Compound TCP backlog threshold $\gamma = 30$. -/
def compoundDefaultGamma : ℝ := 30
theorem compoundDefaultGamma_def : compoundDefaultGamma = 30 := by rfl

/-- The default Compound TCP threshold $\gamma$ is positive. -/
theorem compoundDefaultGamma_pos : 0 < compoundDefaultGamma := by
  rw [compoundDefaultGamma_def]; norm_num

/-- Default Compound TCP delay-reduction slope $\zeta = 0.5 = 1/2$. -/
def compoundDefaultZeta : ℝ := 0.5
theorem compoundDefaultZeta_def : compoundDefaultZeta = 0.5 := by rfl

/-- The default Compound TCP parameter $\zeta$ is positive. -/
theorem compoundDefaultZeta_pos : 0 < compoundDefaultZeta := by
  rw [compoundDefaultZeta_def]; norm_num

/-- TCP Reno additive-increase window update
$\mathsf{w}(t_{n+1}) = \mathsf{w}(t_n) + 1/\mathsf{w}(t_n)$ on positive acknowledgement. -/
def renoWindowNextAck (w : ℝ) : ℝ := w + 1 / w
theorem renoWindowNextAck_def (w : ℝ) : renoWindowNextAck w = w + 1 / w := by rfl

/-- TCP Reno multiplicative-decrease window update $\mathsf{w}(t_{n+1}) = \mathsf{w}(t_n)/2$
on packet loss. -/
def renoWindowNextLoss (w : ℝ) : ℝ := w / 2
theorem renoWindowNextLoss_def (w : ℝ) : renoWindowNextLoss w = w / 2 := by rfl

/-- Unified TCP Reno window update rule dispatching on packet loss versus positive
acknowledgement. -/
def renoWindowNext (loss : Bool) (w : ℝ) : ℝ := if loss then w / 2 else w + 1 / w
theorem renoWindowNext_def (loss : Bool) (w : ℝ) :
    renoWindowNext loss w = if loss then w / 2 else w + 1 / w := by rfl

@[simp] theorem renoWindowNext_true (w : ℝ) :
    renoWindowNext true w = renoWindowNextLoss w := by rfl

@[simp] theorem renoWindowNext_false (w : ℝ) :
    renoWindowNext false w = renoWindowNextAck w := by rfl

/-- TCP Illinois additive-increase window update
$\mathsf{w}(t_{n+1}) = \mathsf{w}(t_n) + \alpha_{\max}/\mathsf{w}(t_n)$ on positive acknowledgement
in the negligible-queuing-delay regime. -/
def illinoisWindowNextAck (α_max w : ℝ) : ℝ := w + α_max / w
theorem illinoisWindowNextAck_def (α_max w : ℝ) :
    illinoisWindowNextAck α_max w = w + α_max / w := by rfl

/-- TCP Illinois multiplicative-decrease window update
$\mathsf{w}(t_{n+1}) = (1 - \beta_{\min})\,\mathsf{w}(t_n)$ on packet loss in the
negligible-queuing-delay regime. -/
def illinoisWindowNextLoss (β_min w : ℝ) : ℝ := (1 - β_min) * w
theorem illinoisWindowNextLoss_def (β_min w : ℝ) :
    illinoisWindowNextLoss β_min w = (1 - β_min) * w := by rfl

/-- Unified TCP Illinois window update rule in the negligible-queuing-delay regime. -/
def illinoisWindowNext (loss : Bool) (α_max β_min w : ℝ) : ℝ :=
  if loss then (1 - β_min) * w else w + α_max / w
theorem illinoisWindowNext_def (loss : Bool) (α_max β_min w : ℝ) :
    illinoisWindowNext loss α_max β_min w =
      if loss then (1 - β_min) * w else w + α_max / w := by rfl

@[simp] theorem illinoisWindowNext_true (α_max β_min w : ℝ) :
    illinoisWindowNext true α_max β_min w = illinoisWindowNextLoss β_min w := by rfl

@[simp] theorem illinoisWindowNext_false (α_max β_min w : ℝ) :
    illinoisWindowNext false α_max β_min w = illinoisWindowNextAck α_max w := by rfl

/-- TCP Illinois with $\alpha_{\max} = 1$ and $\beta_{\min} = 1/2$ reduces identically to TCP
Reno. -/
theorem illinoisWindowNext_eq_renoWindowNext (loss : Bool) (w : ℝ) :
    illinoisWindowNext loss 1 (1 / 2) w = renoWindowNext loss w := by
  cases loss
  · rw [illinoisWindowNext_false, renoWindowNext_false, illinoisWindowNextAck_def,
      renoWindowNextAck_def]
  · rw [illinoisWindowNext_true, renoWindowNext_true, illinoisWindowNextLoss_def,
      renoWindowNextLoss_def]
    ring

/-- Default TCP Illinois maximum additive-increase parameter $\alpha_{\max} = 10$. -/
def illinoisDefaultAlphaMax : ℝ := 10
theorem illinoisDefaultAlphaMax_def : illinoisDefaultAlphaMax = 10 := by rfl

/-- The default TCP Illinois parameter $\alpha_{\max}$ is positive. -/
theorem illinoisDefaultAlphaMax_pos : 0 < illinoisDefaultAlphaMax := by
  rw [illinoisDefaultAlphaMax_def]; norm_num

/-- Default TCP Illinois minimum multiplicative-decrease parameter $\beta_{\min} = 0.125 = 1/8$. -/
def illinoisDefaultBetaMin : ℝ := 0.125
theorem illinoisDefaultBetaMin_def : illinoisDefaultBetaMin = 0.125 := by rfl

/-- The default TCP Illinois parameter $\beta_{\min}$ is positive. -/
theorem illinoisDefaultBetaMin_pos : 0 < illinoisDefaultBetaMin := by
  rw [illinoisDefaultBetaMin_def]; norm_num

/-- The default TCP Illinois parameter $\beta_{\min}$ is strictly less than $1$. -/
theorem illinoisDefaultBetaMin_lt_one : illinoisDefaultBetaMin < 1 := by
  rw [illinoisDefaultBetaMin_def]; norm_num

/-! ### Section 3: Generalised TCP Fluid Model & Drop-Tail Edge Loss Models -/

/-- Average flow rate $x_m(t) = \mathsf{w}_m(t)/\tau_m$ for window size $\mathsf{w}_m(t)$ and
round-trip time $\tau_m$. -/
def avgFlowRate (w τ : ℝ) : ℝ := w / τ
theorem avgFlowRate_def (w τ : ℝ) : avgFlowRate w τ = w / τ := by rfl

@[simp] theorem avgFlowRate_mul_rtt {w τ : ℝ} (hτ : τ ≠ 0) : avgFlowRate w τ * τ = w := by
  rw [avgFlowRate_def, div_mul_cancel₀ w hτ]

/-- Right-hand side of the generalised TCP fluid differential equation:
$\dot{\mathsf{w}}_m(t) = (\mathsf{w}_m(t-\tau_m)/\tau_m)\,
\bigl(i(\mathsf{w}_m(t))(1 - p_m(t-\tau_m)) - d(\mathsf{w}_m(t))p_m(t-\tau_m)\bigr)$. -/
def genTcpFluidRHS (inc dec : ℝ → ℝ) (τ w_now w_del p_del : ℝ) : ℝ :=
  (w_del / τ) * (inc w_now * (1 - p_del) - dec w_now * p_del)
theorem genTcpFluidRHS_def (inc dec : ℝ → ℝ) (τ w_now w_del p_del : ℝ) :
    genTcpFluidRHS inc dec τ w_now w_del p_del =
      (w_del / τ) * (inc w_now * (1 - p_del) - dec w_now * p_del) := by rfl

/-- Compound TCP window increase function $i(\mathsf{w}) = \alpha \mathsf{w}^{k-1}$. -/
def compoundWindowInc (α k w : ℝ) : ℝ := α * w ^ (k - 1)
theorem compoundWindowInc_def (α k w : ℝ) : compoundWindowInc α k w = α * w ^ (k - 1) := by rfl

/-- Compound TCP window decrease function $d(\mathsf{w}) = \beta \mathsf{w}$. -/
def compoundWindowDec (β w : ℝ) : ℝ := β * w
theorem compoundWindowDec_def (β w : ℝ) : compoundWindowDec β w = β * w := by rfl

/-- TCP Reno window increase function $i(\mathsf{w}) = 1/\mathsf{w}$. -/
def renoWindowInc (w : ℝ) : ℝ := 1 / w
theorem renoWindowInc_def (w : ℝ) : renoWindowInc w = 1 / w := by rfl

/-- TCP Reno window decrease function $d(\mathsf{w}) = \mathsf{w}/2$. -/
def renoWindowDec (w : ℝ) : ℝ := w / 2
theorem renoWindowDec_def (w : ℝ) : renoWindowDec w = w / 2 := by rfl

/-- TCP Illinois window increase function $i(\mathsf{w}) = \alpha_{\max}/\mathsf{w}$. -/
def illinoisWindowInc (α_max w : ℝ) : ℝ := α_max / w
theorem illinoisWindowInc_def (α_max w : ℝ) : illinoisWindowInc α_max w = α_max / w := by rfl

/-- TCP Illinois window decrease function $d(\mathsf{w}) = \beta_{\min}\mathsf{w}$. -/
def illinoisWindowDec (β_min w : ℝ) : ℝ := β_min * w
theorem illinoisWindowDec_def (β_min w : ℝ) : illinoisWindowDec β_min w = β_min * w := by rfl

/-- For $k = 0$, the Compound TCP window increase function reduces to the TCP Illinois window
increase function with parameter $\alpha$. -/
theorem compoundWindowInc_zero_eq_illinoisWindowInc (α w : ℝ) :
    compoundWindowInc α 0 w = illinoisWindowInc α w := by
  rw [compoundWindowInc_def, illinoisWindowInc_def, zero_sub, Real.rpow_neg_one, div_eq_mul_inv]

/-- For $\alpha = 1$ and $k = 0$, the Compound TCP window increase function reduces to the TCP Reno
window increase function. -/
theorem compoundWindowInc_one_zero_eq_renoWindowInc (w : ℝ) :
    compoundWindowInc 1 0 w = renoWindowInc w := by
  rw [compoundWindowInc_zero_eq_illinoisWindowInc, illinoisWindowInc_def, renoWindowInc_def]

/-- The Compound TCP and TCP Illinois window decrease functions coincide for matching decrease
parameter $\beta$. -/
theorem compoundWindowDec_eq_illinoisWindowDec (β w : ℝ) :
    compoundWindowDec β w = illinoisWindowDec β w := by rfl

/-- For $\beta = 1/2$, the Compound TCP window decrease function reduces to the TCP Reno window
decrease function. -/
theorem compoundWindowDec_half_eq_renoWindowDec (w : ℝ) :
    compoundWindowDec (1 / 2) w = renoWindowDec w := by
  rw [compoundWindowDec_def, renoWindowDec_def]; ring

/-- For $\alpha_{\max} = 1$, the TCP Illinois window increase function reduces to the TCP Reno
window increase function. -/
theorem illinoisWindowInc_one_eq_renoWindowInc (w : ℝ) :
    illinoisWindowInc 1 w = renoWindowInc w := by rfl

/-- For $\beta_{\min} = 1/2$, the TCP Illinois window decrease function reduces to the TCP Reno
window decrease function. -/
theorem illinoisWindowDec_half_eq_renoWindowDec (w : ℝ) :
    illinoisWindowDec (1 / 2) w = renoWindowDec w := by
  rw [illinoisWindowDec_def, renoWindowDec_def]; ring

/-- Small-buffer Drop-Tail edge packet loss probability for smooth traffic:
$p_m(\mathsf{w}_m) = (\mathsf{w}_m/(c'_m \tau_m))^{b_m}$. -/
def edgeLossSmallSmooth (c' τ b w : ℝ) : ℝ := (w / (c' * τ)) ^ b
theorem edgeLossSmallSmooth_def (c' τ b w : ℝ) :
    edgeLossSmallSmooth c' τ b w = (w / (c' * τ)) ^ b := by rfl

/-- Small-buffer Drop-Tail edge packet loss probability for bursty traffic with window-proportional
batch size $\mathsf{w}_m$:
$p_m(\mathsf{w}_m) = (1/\mathsf{w}_m)\,(\mathsf{w}_m/(c'_m \tau_m))^{b_m/\mathsf{w}_m}$. -/
def edgeLossSmallBurstyVar (c' τ b w : ℝ) : ℝ :=
  (1 / w) * (w / (c' * τ)) ^ (b / w)
theorem edgeLossSmallBurstyVar_def (c' τ b w : ℝ) :
    edgeLossSmallBurstyVar c' τ b w = (1 / w) * (w / (c' * τ)) ^ (b / w) := by rfl

/-- Small-buffer Drop-Tail edge packet loss probability for bursty traffic with constant burstiness
parameter $n_m$:
$p_m(\mathsf{w}_m) = (1/n_m)\,(\mathsf{w}_m/(c'_m \tau_m))^{b_m/n_m}$. -/
def edgeLossSmallBursty (c' τ b n w : ℝ) : ℝ :=
  (1 / n) * (w / (c' * τ)) ^ (b / n)
theorem edgeLossSmallBursty_def (c' τ b n w : ℝ) :
    edgeLossSmallBursty c' τ b n w = (1 / n) * (w / (c' * τ)) ^ (b / n) := by rfl

@[simp] theorem edgeLossSmallBursty_one_eq_smooth (c' τ b w : ℝ) :
    edgeLossSmallBursty c' τ b 1 w = edgeLossSmallSmooth c' τ b w := by
  rw [edgeLossSmallBursty_def, edgeLossSmallSmooth_def, div_one, div_one, one_mul]

/-- The variable-batch small-buffer loss model coincides with the constant-batch model evaluated at
$n_m = \mathsf{w}_m$. -/
theorem edgeLossSmallBurstyVar_eq_bursty (c' τ b w : ℝ) :
    edgeLossSmallBurstyVar c' τ b w = edgeLossSmallBursty c' τ b w w := by rfl

/-- Intermediate-buffer router sizing rule $B = c\,\overline{\mathrm{RTT}} / \sqrt{N}$ for link
capacity $c$, average round-trip time $\overline{\mathrm{RTT}}$, and number of flows $N$. -/
def intermediateBufferSize (c rttBar N : ℝ) : ℝ := c * rttBar / Real.sqrt N
theorem intermediateBufferSize_def (c rttBar N : ℝ) :
    intermediateBufferSize c rttBar N = c * rttBar / Real.sqrt N := by rfl

/-- Intermediate-buffer Drop-Tail edge packet loss probability for smooth traffic:
$p_m(\mathsf{w}_m) = ((\mathsf{w}_m - c'_m \tau_m)/\mathsf{w}_m)^+$. -/
def edgeLossInterSmooth (c' τ w : ℝ) : ℝ := posPart ((w - c' * τ) / w)
theorem edgeLossInterSmooth_def (c' τ w : ℝ) :
    edgeLossInterSmooth c' τ w = posPart ((w - c' * τ) / w) := by rfl

/-- Intermediate-buffer Drop-Tail edge packet loss probability for bursty traffic with
window-proportional batch size:
$p_m(\mathsf{w}_m) = (1/\mathsf{w}_m)\,
((\mathsf{w}_m^{\mathsf{w}_m} - (c'_m)^{\mathsf{w}_m}\tau_m^{\mathsf{w}_m}) /
\mathsf{w}_m^{\mathsf{w}_m})^+$. -/
def edgeLossInterBurstyVar (c' τ w : ℝ) : ℝ :=
  (1 / w) * posPart ((w ^ w - c' ^ w * τ ^ w) / w ^ w)
theorem edgeLossInterBurstyVar_def (c' τ w : ℝ) :
    edgeLossInterBurstyVar c' τ w =
      (1 / w) * posPart ((w ^ w - c' ^ w * τ ^ w) / w ^ w) := by rfl

/-- Intermediate-buffer Drop-Tail edge packet loss probability for bursty traffic with constant
burstiness parameter $n_m$:
$p_m(\mathsf{w}_m) = (1/n_m)\,
((\mathsf{w}_m^{n_m} - (c'_m)^{n_m}\tau_m^{n_m})/\mathsf{w}_m^{n_m})^+$. -/
def edgeLossInterBursty (c' τ n w : ℝ) : ℝ :=
  (1 / n) * posPart ((w ^ n - c' ^ n * τ ^ n) / w ^ n)
theorem edgeLossInterBursty_def (c' τ n w : ℝ) :
    edgeLossInterBursty c' τ n w = (1 / n) * posPart ((w ^ n - c' ^ n * τ ^ n) / w ^ n) := by rfl

@[simp] theorem edgeLossInterBursty_one_eq_smooth (c' τ w : ℝ) :
    edgeLossInterBursty c' τ 1 w = edgeLossInterSmooth c' τ w := by
  rw [edgeLossInterBursty_def, edgeLossInterSmooth_def, div_one, one_mul, Real.rpow_one,
    Real.rpow_one, Real.rpow_one]

/-- The variable-batch intermediate-buffer loss model coincides with the constant-batch model
evaluated at $n_m = \mathsf{w}_m$. -/
theorem edgeLossInterBurstyVar_eq_bursty (c' τ w : ℝ) :
    edgeLossInterBurstyVar c' τ w = edgeLossInterBursty c' τ w w := by rfl

/-- When the window size satisfies $0 \le \mathsf{w}_m \le c'_m \tau_m$ (so the average arrival
rate does not exceed the per-flow link capacity), the intermediate-buffer packet loss probability
is zero. -/
theorem edgeLossInterBursty_eq_zero_of_le {c' τ n w : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hn : 0 ≤ n) (hw : 0 ≤ w) (hle : w ≤ c' * τ) :
    edgeLossInterBursty c' τ n w = 0 := by
  rw [edgeLossInterBursty_def, ← Real.mul_rpow hc hτ]
  have hpow : w ^ n ≤ (c' * τ) ^ n := Real.rpow_le_rpow hw hle hn
  have hdiv : (w ^ n - (c' * τ) ^ n) / w ^ n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow) (Real.rpow_nonneg hw n)
  rw [posPart_of_nonpos hdiv, mul_zero]

/-- When $0 \le \mathsf{w}_m \le c'_m \tau_m$, the smooth intermediate-buffer packet loss
probability is zero. -/
theorem edgeLossInterSmooth_eq_zero_of_le {c' τ w : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hw : 0 ≤ w) (hle : w ≤ c' * τ) :
    edgeLossInterSmooth c' τ w = 0 := by
  rw [← edgeLossInterBursty_one_eq_smooth]
  exact edgeLossInterBursty_eq_zero_of_le hc hτ zero_le_one hw hle

/-- When the window size exceeds the bandwidth-delay product ($\mathsf{w}_m > c'_m \tau_m \ge 0$)
and $n_m > 0$, the intermediate-buffer packet loss probability simplifies to
$(1/n_m)\,(1 - (c'_m \tau_m)^{n_m}/\mathsf{w}_m^{n_m})$. -/
theorem edgeLossInterBursty_of_gt {c' τ n w : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hn : 0 < n) (hgt : c' * τ < w) :
    edgeLossInterBursty c' τ n w = (1 / n) * (1 - (c' * τ) ^ n / w ^ n) := by
  have hct : 0 ≤ c' * τ := mul_nonneg hc hτ
  have hw : 0 < w := lt_of_le_of_lt hct hgt
  have hwn_pos : 0 < w ^ n := Real.rpow_pos_of_pos hw n
  have hpow : (c' * τ) ^ n < w ^ n := Real.rpow_lt_rpow hct hgt hn
  rw [edgeLossInterBursty_def, ← Real.mul_rpow hc hτ]
  have hdiv : 0 ≤ (w ^ n - (c' * τ) ^ n) / w ^ n :=
    div_nonneg (sub_nonneg.mpr hpow.le) hwn_pos.le
  rw [posPart_of_nonneg hdiv, sub_div, div_self hwn_pos.ne']

/-- When $\mathsf{w}_m > c'_m \tau_m \ge 0$, the smooth intermediate-buffer packet loss probability
simplifies to $1 - c'_m \tau_m / \mathsf{w}_m$. -/
theorem edgeLossInterSmooth_of_gt {c' τ w : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hgt : c' * τ < w) :
    edgeLossInterSmooth c' τ w = 1 - c' * τ / w := by
  simpa using edgeLossInterBursty_of_gt hc hτ zero_lt_one hgt

/-! ### Equilibrium and Elasticity Factor $g(\mathsf{w}_m^*)$ -/

/-- Equilibrium condition
$i(\mathsf{w}_m^*)(1 - p_m(\mathsf{w}_m^*)) = d(\mathsf{w}_m^*)p_m(\mathsf{w}_m^*)$
for the generalised TCP fluid model. -/
def IsTcpEquilibrium (inc dec p : ℝ → ℝ) (w_eq : ℝ) : Prop :=
  inc w_eq * (1 - p w_eq) = dec w_eq * p w_eq

@[simp] theorem isTcpEquilibrium_iff (inc dec p : ℝ → ℝ) (w_eq : ℝ) :
    IsTcpEquilibrium inc dec p w_eq ↔ inc w_eq * (1 - p w_eq) = dec w_eq * p w_eq := Iff.rfl

/-- At an equilibrium window $\mathsf{w}_m^*$, the generalised TCP fluid right-hand side
vanishes. -/
theorem genTcpFluidRHS_eq_zero_of_isTcpEquilibrium {inc dec p : ℝ → ℝ} {τ w_eq : ℝ}
    (heq : IsTcpEquilibrium inc dec p w_eq) :
    genTcpFluidRHS inc dec τ w_eq w_eq (p w_eq) = 0 := by
  rw [genTcpFluidRHS_def, sub_eq_zero.mpr heq, mul_zero]

/-- At equilibrium, if $i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*) \ne 0$, the equilibrium packet loss
probability is
$p_m(\mathsf{w}_m^*) = i(\mathsf{w}_m^*) / (i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))$. -/
theorem loss_eq_of_isTcpEquilibrium {inc dec p : ℝ → ℝ} {w_eq : ℝ}
    (heq : IsTcpEquilibrium inc dec p w_eq) (hsum : inc w_eq + dec w_eq ≠ 0) :
    p w_eq = inc w_eq / (inc w_eq + dec w_eq) := by
  rw [isTcpEquilibrium_iff] at heq
  exact eq_div_of_mul_eq hsum (by linarith)

/-- At equilibrium, if $i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*) \ne 0$, the equilibrium packet
delivery probability is
$1 - p_m(\mathsf{w}_m^*) = d(\mathsf{w}_m^*) / (i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))$. -/
theorem one_sub_loss_eq_of_isTcpEquilibrium {inc dec p : ℝ → ℝ} {w_eq : ℝ}
    (heq : IsTcpEquilibrium inc dec p w_eq) (hsum : inc w_eq + dec w_eq ≠ 0) :
    1 - p w_eq = dec w_eq / (inc w_eq + dec w_eq) := by
  rw [isTcpEquilibrium_iff] at heq
  exact eq_div_of_mul_eq hsum (by linarith)

/-- At any nonnegative equilibrium window $\mathsf{w}_m^* \ge 0$ with $i(\mathsf{w}_m^*) \ne 0$
under the bursty intermediate-buffer Drop-Tail loss model, the equilibrium window strictly exceeds
the bandwidth-delay product: $c'_m \tau_m < \mathsf{w}_m^*$. -/
theorem mul_lt_of_isTcpEquilibrium_edgeLossInterBursty {inc dec : ℝ → ℝ} {c' τ n w_eq : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hn : 0 ≤ n) (hw : 0 ≤ w_eq) (hinc : inc w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec (edgeLossInterBursty c' τ n) w_eq) :
    c' * τ < w_eq := by
  by_contra hle
  have hp : edgeLossInterBursty c' τ n w_eq = 0 :=
    edgeLossInterBursty_eq_zero_of_le hc hτ hn hw (not_lt.mp hle)
  rw [isTcpEquilibrium_iff, hp, sub_zero, mul_one, mul_zero] at heq
  exact hinc heq

/-- At any nonnegative equilibrium window $\mathsf{w}_m^* \ge 0$ with $i(\mathsf{w}_m^*) \ne 0$
under the smooth intermediate-buffer Drop-Tail loss model, the equilibrium window strictly exceeds
the bandwidth-delay product: $c'_m \tau_m < \mathsf{w}_m^*$. -/
theorem mul_lt_of_isTcpEquilibrium_edgeLossInterSmooth {inc dec : ℝ → ℝ} {c' τ w_eq : ℝ}
    (hc : 0 ≤ c') (hτ : 0 ≤ τ) (hw : 0 ≤ w_eq) (hinc : inc w_eq ≠ 0)
    (heq : IsTcpEquilibrium inc dec (edgeLossInterSmooth c' τ) w_eq) :
    c' * τ < w_eq := by
  have heq' : IsTcpEquilibrium inc dec (edgeLossInterBursty c' τ 1) w_eq := by
    rw [isTcpEquilibrium_iff, edgeLossInterBursty_one_eq_smooth]
    exact (isTcpEquilibrium_iff inc dec (edgeLossInterSmooth c' τ) w_eq).mp heq
  exact mul_lt_of_isTcpEquilibrium_edgeLossInterBursty hc hτ zero_le_one hw hinc heq'

/-- Elasticity factor
$g(\mathsf{w}_m^*) = \bigl(\mathsf{w}_m^* d'(\mathsf{w}_m^*)/d(\mathsf{w}_m^*) -
\mathsf{w}_m^* i'(\mathsf{w}_m^*)/i(\mathsf{w}_m^*)\bigr)\,
\bigl(d(\mathsf{w}_m^*)/(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))\bigr)$
governing the instantaneous damping term in the linearized TCP fluid equations. -/
def tcpElasticityG (inc dec : ℝ → ℝ) (w_eq : ℝ) : ℝ :=
  (w_eq * deriv dec w_eq / dec w_eq - w_eq * deriv inc w_eq / inc w_eq) *
    (dec w_eq / (inc w_eq + dec w_eq))

/-- Unfolding lemma for `tcpElasticityG`. -/
theorem tcpElasticityG_def (inc dec : ℝ → ℝ) (w_eq : ℝ) :
    tcpElasticityG inc dec w_eq =
      (w_eq * deriv dec w_eq / dec w_eq - w_eq * deriv inc w_eq / inc w_eq) *
        (dec w_eq / (inc w_eq + dec w_eq)) := by rfl

private lemma deriv_compoundWindowInc {α k w : ℝ} (hw : 0 < w) :
    deriv (compoundWindowInc α k) w = α * ((k - 1) * w ^ (k - 2)) := by
  have hfun : compoundWindowInc α k = fun x : ℝ ↦ α * x ^ (k - 1) :=
    funext (compoundWindowInc_def α k)
  have hd : HasDerivAt (fun x : ℝ ↦ α * x ^ (k - 1)) (α * ((k - 1) * w ^ (k - 1 - 1))) w := by
    have hr := (Real.hasDerivAt_rpow_const (p := k - 1) (Or.inl hw.ne')).const_mul α
    simpa [mul_comm, mul_left_comm, mul_assoc] using hr
  have hsub : k - 1 - 1 = k - 2 := by ring
  rw [hsub] at hd
  rw [hfun]
  exact hd.deriv

private lemma deriv_compoundWindowDec (β w : ℝ) :
    deriv (compoundWindowDec β) w = β := by
  have hfun : compoundWindowDec β = fun x : ℝ ↦ β * x := funext (compoundWindowDec_def β)
  have hd : HasDerivAt (fun x : ℝ ↦ β * x) (β * 1) w := (hasDerivAt_id w).const_mul β
  rw [hfun, hd.deriv, mul_one]

private lemma deriv_illinoisWindowInc {α_max w : ℝ} (hw : w ≠ 0) :
    deriv (illinoisWindowInc α_max) w = -α_max / w ^ 2 := by
  have hfun : illinoisWindowInc α_max = fun x : ℝ ↦ α_max * x⁻¹ := by
    ext x
    rw [illinoisWindowInc_def, div_eq_mul_inv]
  rw [hfun, ((hasDerivAt_inv hw).const_mul α_max).deriv]
  ring

private lemma deriv_illinoisWindowDec (β_min w : ℝ) :
    deriv (illinoisWindowDec β_min) w = β_min :=
  deriv_compoundWindowDec β_min w

/-- Closed-form elasticity factor $g(\mathsf{w}_m^*)$ for Compound TCP:
$g(\mathsf{w}_m^*) = (2 - k)\,d(\mathsf{w}_m^*)/(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_compound {α β k w_eq : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hw : 0 < w_eq) :
    tcpElasticityG (compoundWindowInc α k) (compoundWindowDec β) w_eq =
      (2 - k) * (compoundWindowDec β w_eq /
        (compoundWindowInc α k w_eq + compoundWindowDec β w_eq)) := by
  rw [tcpElasticityG_def, deriv_compoundWindowInc hw, deriv_compoundWindowDec]
  have hdec_ratio : w_eq * β / compoundWindowDec β w_eq = 1 := by
    rw [compoundWindowDec_def, mul_comm w_eq β]
    exact div_self (mul_ne_zero hβ hw.ne')
  have hpow_mul : w_eq * w_eq ^ (k - 2) = w_eq ^ (k - 1) := by
    have h1 : w_eq ^ (1 : ℝ) * w_eq ^ (k - 2) = w_eq ^ (1 + (k - 2)) :=
      (Real.rpow_add hw 1 (k - 2)).symm
    rw [Real.rpow_one] at h1
    have h2 : 1 + (k - 2) = k - 1 := by ring
    rwa [h2] at h1
  have hinc_ne : compoundWindowInc α k w_eq ≠ 0 := by
    rw [compoundWindowInc_def]
    exact mul_ne_zero hα (Real.rpow_pos_of_pos hw (k - 1)).ne'
  have hinc_ratio :
      w_eq * (α * ((k - 1) * w_eq ^ (k - 2))) / compoundWindowInc α k w_eq = k - 1 := by
    have hnum :
        w_eq * (α * ((k - 1) * w_eq ^ (k - 2))) = (k - 1) * compoundWindowInc α k w_eq := by
      rw [compoundWindowInc_def]
      calc
        w_eq * (α * ((k - 1) * w_eq ^ (k - 2))) = (k - 1) * (α * (w_eq * w_eq ^ (k - 2))) := by
          ring
        _ = (k - 1) * (α * w_eq ^ (k - 1)) := by rw [hpow_mul]
    rw [hnum, mul_div_cancel_right₀ (k - 1) hinc_ne]
  rw [hdec_ratio, hinc_ratio]; ring

/-- At equilibrium, the Compound TCP elasticity factor simplifies to
$g(\mathsf{w}_m^*) = (2 - k)(1 - p_m(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_compound_of_isTcpEquilibrium {α β k w_eq : ℝ} {p : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w_eq)
    (heq : IsTcpEquilibrium (compoundWindowInc α k) (compoundWindowDec β) p w_eq) :
    tcpElasticityG (compoundWindowInc α k) (compoundWindowDec β) w_eq =
      (2 - k) * (1 - p w_eq) := by
  have hinc_pos : 0 < compoundWindowInc α k w_eq := by
    rw [compoundWindowInc_def]
    exact mul_pos hα (Real.rpow_pos_of_pos hw (k - 1))
  have hdec_pos : 0 < compoundWindowDec β w_eq := by
    rw [compoundWindowDec_def]
    exact mul_pos hβ hw
  rw [tcpElasticityG_compound hα.ne' hβ.ne' hw,
    ← one_sub_loss_eq_of_isTcpEquilibrium heq (add_pos hinc_pos hdec_pos).ne']

/-- Closed-form elasticity factor $g(\mathsf{w}_m^*)$ for TCP Illinois:
$g(\mathsf{w}_m^*) = 2\,d(\mathsf{w}_m^*)/(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_illinois {α_max β_min w_eq : ℝ}
    (hα : α_max ≠ 0) (hβ : β_min ≠ 0) (hw : 0 < w_eq) :
    tcpElasticityG (illinoisWindowInc α_max) (illinoisWindowDec β_min) w_eq =
      2 * (illinoisWindowDec β_min w_eq /
        (illinoisWindowInc α_max w_eq + illinoisWindowDec β_min w_eq)) := by
  rw [tcpElasticityG_def, deriv_illinoisWindowInc hw.ne', deriv_illinoisWindowDec]
  have hw_ne : w_eq ≠ 0 := hw.ne'
  have hdec_ratio : w_eq * β_min / illinoisWindowDec β_min w_eq = 1 := by
    rw [illinoisWindowDec_def, mul_comm w_eq β_min]
    exact div_self (mul_ne_zero hβ hw_ne)
  have hinc_ratio : w_eq * (-α_max / w_eq ^ 2) / illinoisWindowInc α_max w_eq = -1 := by
    rw [illinoisWindowInc_def]; field_simp
  rw [hdec_ratio, hinc_ratio]; ring

/-- At equilibrium, the TCP Illinois elasticity factor simplifies to
$g(\mathsf{w}_m^*) = 2(1 - p_m(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_illinois_of_isTcpEquilibrium {α_max β_min w_eq : ℝ} {p : ℝ → ℝ}
    (hα : 0 < α_max) (hβ : 0 < β_min) (hw : 0 < w_eq)
    (heq : IsTcpEquilibrium (illinoisWindowInc α_max) (illinoisWindowDec β_min) p w_eq) :
    tcpElasticityG (illinoisWindowInc α_max) (illinoisWindowDec β_min) w_eq =
      2 * (1 - p w_eq) := by
  have hinc_pos : 0 < illinoisWindowInc α_max w_eq := by
    rw [illinoisWindowInc_def]
    exact div_pos hα hw
  have hdec_pos : 0 < illinoisWindowDec β_min w_eq := by
    rw [illinoisWindowDec_def]
    exact mul_pos hβ hw
  rw [tcpElasticityG_illinois hα.ne' hβ.ne' hw,
    ← one_sub_loss_eq_of_isTcpEquilibrium heq (add_pos hinc_pos hdec_pos).ne']

/-- Closed-form elasticity factor $g(\mathsf{w}_m^*)$ for TCP Reno:
$g(\mathsf{w}_m^*) = 2\,d(\mathsf{w}_m^*)/(i(\mathsf{w}_m^*) + d(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_reno {w_eq : ℝ} (hw : 0 < w_eq) :
    tcpElasticityG renoWindowInc renoWindowDec w_eq =
      2 * (renoWindowDec w_eq / (renoWindowInc w_eq + renoWindowDec w_eq)) := by
  have hinc_eq : renoWindowInc = illinoisWindowInc 1 :=
    funext fun x ↦ (illinoisWindowInc_one_eq_renoWindowInc x).symm
  have hdec_eq : renoWindowDec = illinoisWindowDec (1 / 2) :=
    funext fun x ↦ (illinoisWindowDec_half_eq_renoWindowDec x).symm
  rw [hinc_eq, hdec_eq]
  exact tcpElasticityG_illinois one_ne_zero (by norm_num) hw

/-- At equilibrium, the TCP Reno elasticity factor simplifies to
$g(\mathsf{w}_m^*) = 2(1 - p_m(\mathsf{w}_m^*))$. -/
theorem tcpElasticityG_reno_of_isTcpEquilibrium {w_eq : ℝ} {p : ℝ → ℝ}
    (hw : 0 < w_eq) (heq : IsTcpEquilibrium renoWindowInc renoWindowDec p w_eq) :
    tcpElasticityG renoWindowInc renoWindowDec w_eq = 2 * (1 - p w_eq) := by
  have hinc_pos : 0 < renoWindowInc w_eq := by
    rw [renoWindowInc_def]
    exact div_pos zero_lt_one hw
  have hdec_pos : 0 < renoWindowDec w_eq := by
    rw [renoWindowDec_def]
    exact div_pos hw zero_lt_two
  rw [tcpElasticityG_reno hw,
    ← one_sub_loss_eq_of_isTcpEquilibrium heq (add_pos hinc_pos hdec_pos).ne']

end Papers.arxiv_2303_10220
