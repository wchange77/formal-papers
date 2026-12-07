module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcello Guarro and Ricardo G. Sanfelice,
   "An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization",
   arXiv:2210.10185 (v1), https://arxiv.org/abs/2210.10185. Original paper copyright (c) 2022
   Marcello Guarro and Ricardo G. Sanfelice, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2210_10185.MultiAgentModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-Agent Lyapunov Analysis, Round-Robin Contraction, and Clock/Rate Synchronization

Lean 4 formalization of Section 6.3 (`Results`, compiled lines 2474–2610) of Marcello Guarro and
Ricardo G. Sanfelice, *An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock
Synchronization* (`arXiv:2210.10185v1`, `HySendRec_ClockSync.tex`),
proved under standard Lean axioms.

## Main declarations & source correspondence

* Multi-agent Lyapunov function $\widetilde{V}$ (`\eqref{eqn:lyap_fun_2}`, lines 2477–2490):
  `multiLyapTerm`, `multiLyapFun`, `multiLyapTerm_nonneg`, `multiLyapFun_nonneg`,
  `multiHorizon_nonneg`, `multiHorizon_pos`, `lyapMinEig_multiHorizon_pos`,
  `lyapMaxEig_multiHorizon_pos`, `lyapMinEig_mul_infDist_sq_le_multiLyapFun`,
  `multiLyapFun_le_lyapMaxEig_mul_infDist_sq`.
* Lemma 6.3 (, lines 2494–2500): `multiLyapTermGrad`, `multiLyapGrad`,
  `hasGradientAt_multiLyapTerm`, `hasGradientAt_multiLyapFun`, `gradient_multiLyapFun`,
  `inner_gradient_multiLyapTerm_eq_zero`, `inner_gradient_multiLyapFun_eq_zero`,
  `multiLyapTerm_multiErrorFlowStep`, `multiLyapFun_multiErrorFlowStep`,
  `multiLyapTerm_eq_on_flowSlice`, `multiLyapFun_eq_on_flowSlice`.
* Lemma 6.4 (, `\eqref{eqn:lyap_cond_2}`, lines 2502–2572):
  `jumpLMI_isHermitian`, `lem_V2_jumps_sigma_interval_empty`, `mu_pos_of_jumpLMI`,
  `multiLyapTerm_jump_eq_of_lt_five`, `multiLyapFun_jump_eq_of_lt_five`,
  `multiLyapFun_jump6_sub_le`, `exists_sigma_multiLyapFun_jumps`.
* Theorem 6.5 (lines 2574–2610) and clock/rate synchronization: `multiLyapTerm_cycle_le`,
  `multiLyapFun_le_pow_of_isSolution`, `thm_multiAgent_globallyAttractive`,
  `multiAgent_clock_and_rate_sync`.

## Formalization Notes

1. Lemma 6.4 (, `arXiv:2210.10185v1`, lines 2518, 2571) omits the leading
   minus sign on $(0, \lambda_{\min}(A_g^\top \exp(\dots) P \exp(\dots) A_g - P))$, making the
   interval empty (`lem_V2_jumps_sigma_interval_empty`); even negated, $-\lambda_{\min}(\cdot)$
   exceeds $\sigma_{\max} = \lambda_{\min}(-J)$ (`jumpLMI_sigma_paper_counterexample`).
2. `\eqref{eqn:lyap_cond_2}` (lines 2506, 2578) uses $3c + 3d$ instead of the $N$-child cycle
   horizon `multiHorizon N c d = N * (3 * c + 3 * d)` (`multiAgent_paperHorizon_not_complete`), and
   global attractivity holds on the invariant locus `IsTimerSynced ∧ IsMultiErrorConsistent`
   (`multiAgent_unsyncedTimer_deadlock`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10185

open InnerProductSpace
open scoped Matrix InnerProductSpace Gradient

/-! ### 1. Multi-Agent Lyapunov Function and Rayleigh Sandwich Bounds -/

section MultiAgentLyapunovFunction

/-- Per-child quadratic Lyapunov contribution `lyapQuad P τ̃_i ε_i` for child node `i : Fin N`. -/
noncomputable def multiLyapTerm {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) : ℝ :=
  lyapQuad P (agentTimerCoord (multiBaseState x_ε) i) (multiErrVec x_ε i)
theorem multiLyapTerm_def {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) :
    multiLyapTerm P x_ε i =
      lyapQuad P (agentTimerCoord (multiBaseState x_ε) i) (multiErrVec x_ε i) := rfl

/-- Multi-agent quadratic Lyapunov function summing `multiLyapTerm P x_ε i` over all `i : Fin N`. -/
noncomputable def multiLyapFun (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) : ℝ :=
  ∑ i : Fin N, multiLyapTerm P x_ε i
theorem multiLyapFun_def (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) :
    multiLyapFun N P x_ε = ∑ i : Fin N, multiLyapTerm P x_ε i := rfl

/-- Each per-child Lyapunov term `multiLyapTerm P x_ε i` is nonnegative when `P ≻ 0`. -/
theorem multiLyapTerm_nonneg {N : ℕ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) : 0 ≤ multiLyapTerm P x_ε i := by
  rw [multiLyapTerm_def, lyapQuad_def]
  by_cases h0 : (multiErrVec x_ε i).ofLp = 0 <;>
    [simp [h0]; exact ((lyapMat_posDef hP _).dotProduct_mulVec_pos h0).le]

/-- The multi-agent Lyapunov function `multiLyapFun N P x_ε` is nonnegative when `P ≻ 0`. -/
theorem multiLyapFun_nonneg {N : ℕ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (x_ε : MultiAgentErrorSpace N) : 0 ≤ multiLyapFun N P x_ε :=
  Finset.sum_nonneg fun i _ ↦ multiLyapTerm_nonneg hP x_ε i

/-- Nonnegativity of the `N`-agent round-robin horizon `multiHorizon N c d` for `0 ≤ c ≤ d`. -/
theorem multiHorizon_nonneg (N : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    0 ≤ multiHorizon N c d := by
  have hH : multiHorizon N c d = (N : ℝ) * (3 * c + 3 * d) := rfl
  exact hH ▸ mul_nonneg (Nat.cast_nonneg N) (by linarith)

/-- Strict positivity of `multiHorizon N c d` for `N ≠ 0`, `0 < c`, and `c ≤ d`. -/
theorem multiHorizon_pos (N : ℕ) [NeZero N] {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    0 < multiHorizon N c d := by
  have hH : multiHorizon N c d = (N : ℝ) * (3 * c + 3 * d) := rfl
  exact hH ▸ mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (by linarith)

/-- Strict positivity of `lyapMinEig P (multiHorizon N c d)` for `P ≻ 0` and `0 ≤ c ≤ d`. -/
theorem lyapMinEig_multiHorizon_pos (N : ℕ) {c d : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef) : 0 < lyapMinEig P (multiHorizon N c d) :=
  lyapMinEig_pos hP (multiHorizon_nonneg N hc hcd)

/-- Strict positivity of `lyapMaxEig P (multiHorizon N c d)` for `P ≻ 0` and `0 ≤ c ≤ d`. -/
theorem lyapMaxEig_multiHorizon_pos (N : ℕ) {c d : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef) : 0 < lyapMaxEig P (multiHorizon N c d) :=
  (lyapMinEig_multiHorizon_pos N hc hcd hP).trans_le
    (lyapMinEig_le_lyapMaxEig P (multiHorizon_nonneg N hc hcd))

/-- Lower quadratic Rayleigh bound relating `multiLyapFun N P x_ε` to the squared distance from
`multiSyncSet N c d` across `multiErrorStateSet N c d`. -/
theorem lyapMinEig_mul_infDist_sq_le_multiLyapFun {N : ℕ} {c d : ℝ}
    (P : Matrix (Fin 2) (Fin 2) ℝ) {x_ε : MultiAgentErrorSpace N}
    (hx : x_ε ∈ multiErrorStateSet N c d) :
    lyapMinEig P (multiHorizon N c d) * (Metric.infDist x_ε (multiSyncSet N c d)) ^ 2 ≤
      multiLyapFun N P x_ε := by
  rw [infDist_multiSyncSet_sq_eq_sum hx, Finset.mul_sum, multiLyapFun_def]
  exact Finset.sum_le_sum fun i _ ↦
    (multiLyapTerm_def P x_ε i).symm ▸ lyapMinEig_mul_norm_sq_le_lyapQuad P (hx.2.1 i) _

/-- Upper quadratic Rayleigh bound relating `multiLyapFun N P x_ε` to the squared distance from
`multiSyncSet N c d` across `multiErrorStateSet N c d`. -/
theorem multiLyapFun_le_lyapMaxEig_mul_infDist_sq {N : ℕ} {c d : ℝ}
    (P : Matrix (Fin 2) (Fin 2) ℝ) {x_ε : MultiAgentErrorSpace N}
    (hx : x_ε ∈ multiErrorStateSet N c d) :
    multiLyapFun N P x_ε ≤
      lyapMaxEig P (multiHorizon N c d) * (Metric.infDist x_ε (multiSyncSet N c d)) ^ 2 := by
  rw [infDist_multiSyncSet_sq_eq_sum hx, Finset.mul_sum, multiLyapFun_def]
  exact Finset.sum_le_sum fun i _ ↦
    (multiLyapTerm_def P x_ε i).symm ▸ lyapQuad_le_lyapMaxEig_mul_norm_sq P (hx.2.1 i) _

end MultiAgentLyapunovFunction

/-! ### 2. Flow Gradient, Vanishing Directional Derivative, and Flow-Slice Constancy -/

section FlowGradient

private lemma lyapQuad_expand (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P r ε = P 0 0 * (ε 0 + ε 1 * r) ^ 2 +
      (P 0 1 + P 1 0) * ε 1 * (ε 0 + ε 1 * r) + P 1 1 * (ε 1) ^ 2 := by
  have hP2 : P = mat2 (P 0 0) (P 0 1) (P 1 0) (P 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [lyapQuad_def, lyapMat_def, exp_smul_driftMat, mat2_transpose]; nth_rw 1 [hP2]
  rw [mat2_mul, mat2_mul]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_zero_zero,
    mat2_zero_one, mat2_one_zero, mat2_one_one]
  change ε 0 * _ + ε 1 * _ = _; ring

private noncomputable def errCoordCLM (N : ℕ) (i : Fin N) (k : Fin 2) :
    MultiAgentErrorSpace N →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) k).comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) i).comp
      (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) (MultiAgentSpace N)))
private noncomputable def timerCoordCLM (N : ℕ) (i : Fin N) : MultiAgentErrorSpace N →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : (Fin N × Fin 3) ⊕ Fin 18 ↦ ℝ) (Sum.inl (i, 2))).comp
    (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) (MultiAgentSpace N))
private lemma errCoordCLM_apply {N : ℕ} (z : MultiAgentErrorSpace N) (i : Fin N) (k : Fin 2) :
    errCoordCLM N i k z = multiErrVec z i k := rfl
private lemma timerCoordCLM_apply {N : ℕ} (z : MultiAgentErrorSpace N) (i : Fin N) :
    timerCoordCLM N i z = agentTimerCoord (multiBaseState z) i := rfl

/-- Explicit Euclidean gradient vector of `multiLyapTerm P · i` at `x_ε`. -/
noncomputable def multiLyapTermGrad {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) : MultiAgentErrorSpace N :=
  let e0 := multiErrVec x_ε i 0; let e1 := multiErrVec x_ε i 1
  let r := agentTimerCoord (multiBaseState x_ε) i; let u := e0 + e1 * r
  let cu := 2 * P 0 0 * u + (P 0 1 + P 1 0) * e1
  mkMultiErrorState
    (Pi.single i (WithLp.toLp 2 ![cu, cu * r + (P 0 1 + P 1 0) * u + 2 * P 1 1 * e1]))
    (EuclideanSpace.single (Sum.inl (i, 2)) (cu * e1))
theorem multiLyapTermGrad_def {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) :
    multiLyapTermGrad P x_ε i =
      let e0 := multiErrVec x_ε i 0; let e1 := multiErrVec x_ε i 1
      let r := agentTimerCoord (multiBaseState x_ε) i; let u := e0 + e1 * r
      let cu := 2 * P 0 0 * u + (P 0 1 + P 1 0) * e1
      mkMultiErrorState
        (Pi.single i (WithLp.toLp 2 ![cu, cu * r + (P 0 1 + P 1 0) * u + 2 * P 1 1 * e1]))
        (EuclideanSpace.single (Sum.inl (i, 2)) (cu * e1)) := rfl

/-- Explicit Euclidean gradient vector of `multiLyapFun N P` at `x_ε : MultiAgentErrorSpace N`. -/
noncomputable def multiLyapGrad (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) : MultiAgentErrorSpace N :=
  ∑ i : Fin N, multiLyapTermGrad P x_ε i
theorem multiLyapGrad_def (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : MultiAgentErrorSpace N) :
    multiLyapGrad N P x_ε = ∑ i : Fin N, multiLyapTermGrad P x_ε i := rfl

private lemma inner_multiLyapTermGrad {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε h : MultiAgentErrorSpace N) (i : Fin N) :
    let e0 := multiErrVec x_ε i 0; let e1 := multiErrVec x_ε i 1
    let r := agentTimerCoord (multiBaseState x_ε) i; let u := e0 + e1 * r
    let cu := 2 * P 0 0 * u + (P 0 1 + P 1 0) * e1
    ⟪multiLyapTermGrad P x_ε i, h⟫_ℝ =
      cu * multiErrVec h i 0 + (cu * r + (P 0 1 + P 1 0) * u + 2 * P 1 1 * e1) * multiErrVec h i 1 +
        (cu * e1) * agentTimerCoord (multiBaseState h) i := by
  dsimp only
  set cu := 2 * P 0 0 * (multiErrVec x_ε i 0 + multiErrVec x_ε i 1 *
    agentTimerCoord (multiBaseState x_ε) i) + (P 0 1 + P 1 0) * multiErrVec x_ε i 1
  set de1 := cu * agentTimerCoord (multiBaseState x_ε) i + (P 0 1 + P 1 0) *
    (multiErrVec x_ε i 0 + multiErrVec x_ε i 1 * agentTimerCoord (multiBaseState x_ε) i) +
    2 * P 1 1 * multiErrVec x_ε i 1
  have hg : multiLyapTermGrad P x_ε i = mkMultiErrorState
      (Pi.single i (WithLp.toLp 2 ![cu, de1]))
      (EuclideanSpace.single (Sum.inl (i, 2)) (cu * multiErrVec x_ε i 1)) := rfl
  rw [hg, WithLp.prod_inner_apply, PiLp.inner_apply]
  change (∑ m : Fin N, ⟪Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) i
      (WithLp.toLp 2 ![cu, de1]) m, multiErrVec h m⟫_ℝ) +
    ⟪EuclideanSpace.single (Sum.inl (i, 2)) (cu * multiErrVec x_ε i 1), multiBaseState h⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    change multiErrVec h i 0 * cu + multiErrVec h i 1 * de1 +
      cu * multiErrVec x_ε i 1 * agentTimerCoord (multiBaseState h) i = _; ring
  · intro m _ hm; rw [Pi.single_eq_of_ne hm, inner_zero_left]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every child Lyapunov term `multiLyapTerm P · i` admits `multiLyapTermGrad P x_ε i` as its
gradient at `x_ε`. -/
theorem hasGradientAt_multiLyapTerm {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) :
    HasGradientAt (fun z ↦ multiLyapTerm P z i) (multiLyapTermGrad P x_ε i) x_ε := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun z : MultiAgentErrorSpace N ↦ multiLyapTerm P z i) =
      fun z ↦ P 0 0 * ((errCoordCLM N i 0 z + errCoordCLM N i 1 z * timerCoordCLM N i z) *
          (errCoordCLM N i 0 z + errCoordCLM N i 1 z * timerCoordCLM N i z)) +
        (P 0 1 + P 1 0) * errCoordCLM N i 1 z *
          (errCoordCLM N i 0 z + errCoordCLM N i 1 z * timerCoordCLM N i z) +
        P 1 1 * (errCoordCLM N i 1 z * errCoordCLM N i 1 z) := by
    funext z; rw [multiLyapTerm_def, lyapQuad_expand]
    simp only [errCoordCLM_apply, timerCoordCLM_apply, sq]
  rw [hfun]
  have hd0 := (errCoordCLM N i 0).hasFDerivAt (x := x_ε)
  have hd1 := (errCoordCLM N i 1).hasFDerivAt (x := x_ε)
  have hdr := (timerCoordCLM N i).hasFDerivAt (x := x_ε)
  have hdu := hd0.fun_add (hd1.fun_mul hdr)
  refine ((((hdu.fun_mul hdu).const_mul (P 0 0)).fun_add
    ((hd1.const_mul (P 0 1 + P 1 0)).fun_mul hdu)).fun_add
    ((hd1.fun_mul hd1).const_mul (P 1 1))).congr_fderiv ?_
  ext h; rw [toDual_apply_apply, inner_multiLyapTermGrad]
  simp only [_root_.add_apply, _root_.smul_apply, errCoordCLM_apply, timerCoordCLM_apply,
    smul_eq_mul]; ring

/-- `multiLyapFun N P` admits `multiLyapGrad N P x_ε` as its gradient at every `x_ε`. -/
theorem hasGradientAt_multiLyapFun (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) :
    HasGradientAt (multiLyapFun N P) (multiLyapGrad N P x_ε) x_ε := by
  rw [hasGradientAt_iff_hasFDerivAt, multiLyapGrad_def, map_sum]
  have hfun : multiLyapFun N P = ∑ i : Fin N, fun z ↦ multiLyapTerm P z i := by
    ext z; simp [multiLyapFun_def]
  rw [hfun]; exact HasFDerivAt.sum fun i _ ↦ (hasGradientAt_multiLyapTerm P x_ε i).hasFDerivAt

/-- Formula for `∇ (multiLyapFun N P) x_ε` at every `x_ε : MultiAgentErrorSpace N`. -/
theorem gradient_multiLyapFun (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) :
    ∇ (multiLyapFun N P) x_ε = multiLyapGrad N P x_ε :=
  (hasGradientAt_multiLyapFun N P x_ε).gradient

/-- The directional derivative of each child Lyapunov term `multiLyapTerm P · i` along the flow
vector field `multiErrorFlowMap N` vanishes identically across `MultiAgentErrorSpace N`. -/
theorem inner_gradient_multiLyapTerm_eq_zero {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (i : Fin N) :
    ⟪∇ (fun z ↦ multiLyapTerm P z i) x_ε, multiErrorFlowMap N x_ε⟫_ℝ = 0 := by
  rw [(hasGradientAt_multiLyapTerm P x_ε i).gradient, inner_multiLyapTermGrad]
  have htimer : agentTimerCoord (multiBaseState (multiErrorFlowMap N x_ε)) i = -1 := rfl
  rw [multiErrVec_multiErrorFlowMap_zero, multiErrVec_multiErrorFlowMap_one, htimer]; ring

/-- The directional derivative of `multiLyapFun N P` along `multiErrorFlowMap N` vanishes
identically at every state `x_ε : MultiAgentErrorSpace N`. -/
theorem inner_gradient_multiLyapFun_eq_zero (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) :
    ⟪∇ (multiLyapFun N P) x_ε, multiErrorFlowMap N x_ε⟫_ℝ = 0 := by
  rw [gradient_multiLyapFun, multiLyapGrad_def, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← (hasGradientAt_multiLyapTerm P x_ε i).gradient]
  exact inner_gradient_multiLyapTerm_eq_zero P x_ε i

/-- Each child Lyapunov term `multiLyapTerm P · i` is invariant under `multiErrorFlowStep`. -/
theorem multiLyapTerm_multiErrorFlowStep {N : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (t : ℝ) (i : Fin N) :
    multiLyapTerm P (multiErrorFlowStep x_ε t) i = multiLyapTerm P x_ε i := by
  rw [multiLyapTerm_def, multiLyapTerm_def, lyapQuad_expand, lyapQuad_expand]
  have he0 : multiErrVec (multiErrorFlowStep x_ε t) i 0 =
      multiErrVec x_ε i 0 + multiErrVec x_ε i 1 * t := rfl
  have he1 : multiErrVec (multiErrorFlowStep x_ε t) i 1 = multiErrVec x_ε i 1 := rfl
  have htr : agentTimerCoord (multiBaseState (multiErrorFlowStep x_ε t)) i =
      agentTimerCoord (multiBaseState x_ε) i - t := rfl
  rw [he0, he1, htr]; ring

/-- The multi-agent Lyapunov function `multiLyapFun N P` is invariant under `multiErrorFlowStep`. -/
theorem multiLyapFun_multiErrorFlowStep (N : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ε : MultiAgentErrorSpace N) (t : ℝ) :
    multiLyapFun N P (multiErrorFlowStep x_ε t) = multiLyapFun N P x_ε := by
  simp_rw [multiLyapFun_def, multiLyapTerm_multiErrorFlowStep]

/-- Along every continuous-time flow slice `[a, b] × {j}` of any solution `(E_dom, φ)` of
`multiAgentErrorHybridSystem N c d μ`, each child component `multiLyapTerm P (φ (t, j)) i` is
constant. -/
theorem multiLyapTerm_eq_on_flowSlice {N : ℕ} {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom φ)
    {j : ℕ} {a b t : ℝ} (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom)
    (ht : t ∈ Set.Icc a b) (P : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin N) :
    multiLyapTerm P (φ (t, j)) i = multiLyapTerm P (φ (a, j)) i := by
  rw [(slice_eq_multiErrorFlowStep hsol ha hb).1 t ht, multiLyapTerm_multiErrorFlowStep]

/-- Along every continuous-time flow slice `[a, b] × {j}` of any solution `(E_dom, φ)` of
`multiAgentErrorHybridSystem N c d μ`, `multiLyapFun N P (φ (t, j))` is constant. -/
theorem multiLyapFun_eq_on_flowSlice {N : ℕ} {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom φ)
    {j : ℕ} {a b t : ℝ} (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom)
    (ht : t ∈ Set.Icc a b) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    multiLyapFun N P (φ (t, j)) = multiLyapFun N P (φ (a, j)) := by
  rw [(slice_eq_multiErrorFlowStep hsol ha hb).1 t ht, multiLyapFun_multiErrorFlowStep]

end FlowGradient

/-! ### 3. Jump LMI Sign Discrepancy and Repaired Jump Decrease -/

section JumpDecrease

/-- Symmetry (`IsHermitian`) of `jumpLMI c d μ T P` whenever `P` is Hermitian. -/
theorem jumpLMI_isHermitian (c d μ T : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsHermitian) : (jumpLMI c d μ T P).IsHermitian := by
  simpa using (neg_jumpLMI_isHermitian c d μ T hP).neg

/-- Whenever `P ≻ 0` and `-jumpLMI c d μ T P ≻ 0`, the matrix `jumpLMI c d μ T P` is negative
definite, so its minimum eigenvalue is strictly negative and the un-negated open interval
`(0, λ_min(jumpLMI c d μ T P))` is empty. -/
theorem lem_V2_jumps_sigma_interval_empty {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hLMI : (-jumpLMI c d μ T P).PosDef) :
    let hJ := jumpLMI_isHermitian c d μ T hP.isHermitian
    hJ.eigenvalues₀ ⟨1, by decide⟩ < 0 ∧
      Set.Ioo (0 : ℝ) (hJ.eigenvalues₀ ⟨1, by decide⟩) = ∅ := by
  intro hJ; set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀.ofLp ≠ 0 := fun hz ↦ by have h0 := congrFun hz 0; simp [e₀] at h0
  have hray := hJ.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₀
  have hidx : (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 2))) = ⟨1, by decide⟩ := by ext; simp
  have hinner : ⟪e₀, (jumpLMI c d μ T P).toEuclideanLin e₀⟫_ℝ =
      -(e₀.ofLp ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ e₀.ofLp)) := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.neg_mulVec,
      dotProduct, Fin.sum_univ_two, Pi.neg_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hidx, he₀_norm, one_pow, mul_one, hinner] at hray
  have hpos : 0 < e₀.ofLp ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ e₀.ofLp) :=
    hLMI.dotProduct_mulVec_pos he₀_ne
  have hlt : hJ.eigenvalues₀ ⟨1, by decide⟩ < 0 := by linarith
  exact ⟨hlt, Set.Ioo_eq_empty (not_lt.mpr hlt.le)⟩

/-- Feasibility of `-jumpLMI c d μ T P ≻ 0` with `P ≻ 0`, `0 < c`, and `c ≤ d` automatically
implies `0 < μ`. -/
theorem mu_pos_of_jumpLMI {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hP : P.PosDef) (hLMI : (-jumpLMI c d μ T P).PosDef) :
    0 < μ := by
  have habs := abs_one_sub_mul_gamma2_lt_one_of_isJumpLyapunovMatrix ⟨hP, hLMI⟩
  have hlt : 1 - μ * gamma2 c d < 1 := (abs_lt.mp habs).2
  have hγ2 : 0 < gamma2 c d := by rw [gamma2_def]; linarith
  nlinarith

/-- At intermediate protocol jumps `k.1 < 5`, every child Lyapunov term `multiLyapTerm P · m` is
unchanged across `multiErrorJumpMapPiece N c d μ i k`. -/
theorem multiLyapTerm_jump_eq_of_lt_five {N : ℕ} (c d μ : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : MultiAgentErrorSpace N)
    (i m : Fin N) {k : Fin 6} (hk : k.1 < 5) :
    multiLyapTerm P (multiErrorJumpMapPiece N c d μ i k x_ε) m = multiLyapTerm P x_ε m := by
  rcases k with ⟨kv, hkv⟩; change kv < 5 at hk; interval_cases kv <;> rfl

/-- At intermediate protocol jumps `k.1 < 5`, `multiLyapFun N P` experiences zero net change across
`multiErrorJumpMapPiece N c d μ i k`. -/
theorem multiLyapFun_jump_eq_of_lt_five {N : ℕ} (c d μ : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : MultiAgentErrorSpace N)
    (i : Fin N) {k : Fin 6} (hk : k.1 < 5) :
    multiLyapFun N P (multiErrorJumpMapPiece N c d μ i k x_ε) - multiLyapFun N P x_ε = 0 := by
  rw [multiLyapFun_def, multiLyapFun_def, sub_eq_zero]
  exact Finset.sum_congr rfl fun m _ ↦ multiLyapTerm_jump_eq_of_lt_five c d μ P x_ε i m hk

private lemma lyapQuad_zero_eq_dot (P : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P 0 ε = ε.ofLp ⬝ᵥ (P *ᵥ ε.ofLp) := by
  have h1 : mat2 1 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  rw [lyapQuad_def, lyapMat_def, zero_smul, ← zero_smul ℝ driftMat, exp_smul_driftMat,
    mat2_transpose, h1, Matrix.one_mul, Matrix.mul_one]

/-- At completion jump `k = 5` for child `i : Fin N` from an error-consistent state in
`multiInitSet N c d ∩ multiErrorJumpSetPiece N c d i 5`, `multiLyapFun N P` decreases by at least
`σ * ‖multiErrVec x_ε i‖ ^ 2`, `multiLyapTerm P · i` contracts by factor
`1 - σ / lyapMaxEig P (multiHorizon N c d)`, and all other child terms `m ≠ i` remain unchanged. -/
theorem multiLyapFun_jump6_sub_le {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {i : Fin N} {x_ε : MultiAgentErrorSpace N}
    (hxM : x_ε ∈ multiInitSet N c d) (hxD : x_ε ∈ multiErrorJumpSetPiece N c d i 5)
    (hC : IsMultiErrorConsistent x_ε) :
    let g := multiErrorJumpMapPiece N c d μ i 5 x_ε
    multiLyapFun N P g - multiLyapFun N P x_ε ≤ -σ * ‖multiErrVec x_ε i‖ ^ 2 ∧
      multiLyapTerm P g i ≤
        (1 - σ / lyapMaxEig P (multiHorizon N c d)) * multiLyapTerm P x_ε i ∧
      ∀ m ≠ i, multiLyapTerm P g m = multiLyapTerm P x_ε m := by
  intro g; set T := multiHorizon N c d
  have hT : 0 ≤ T := multiHorizon_nonneg N hc hcd
  obtain ⟨_, _, hgi, hgm⟩ := multiErrVec_jump6_eq_jumpGainMat (μ := μ) hxM hxD hC
  have hbase : multiBaseState g = multiJumpMapPiece N c d μ i 5 (multiBaseState x_ε) :=
    multiBaseState_mErrJumpMapH c d μ T i 5 x_ε
  have hother : ∀ m ≠ i, multiLyapTerm P g m = multiLyapTerm P x_ε m := fun m hm ↦ by
    rw [multiLyapTerm_def, multiLyapTerm_def, hgm m hm, hbase,
      agentTimerCoord_multiJumpMapPiece_five]
    simp [hm]
  have htim_pre : agentTimerCoord (multiBaseState x_ε) i = 0 := hxD.2.2.2.2 rfl
  have htim_post : agentTimerCoord (multiBaseState g) i = T := by
    rw [hbase, agentTimerCoord_multiJumpMapPiece_five]; simp [T]
  set εi := multiErrVec x_ε i; set Ag := jumpGainMat (gamma1 c d) (gamma2 c d) μ
  have hterm_diff : multiLyapTerm P g i - multiLyapTerm P x_ε i =
      εi.ofLp ⬝ᵥ (jumpLMI c d μ T P *ᵥ εi.ofLp) := by
    rw [multiLyapTerm_def, multiLyapTerm_def, htim_post, htim_pre, hgi, lyapQuad_def,
      lyapQuad_zero_eq_dot, jumpLMI_def, Matrix.sub_mulVec, dotProduct_sub]
    have hcongr : εi.ofLp ⬝ᵥ ((Agᵀ * lyapMat P T * Ag) *ᵥ εi.ofLp) =
        (Ag *ᵥ εi.ofLp) ⬝ᵥ (lyapMat P T *ᵥ (Ag *ᵥ εi.ofLp)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    change (Ag *ᵥ εi.ofLp) ⬝ᵥ (lyapMat P T *ᵥ (Ag *ᵥ εi.ofLp)) - εi.ofLp ⬝ᵥ (P *ᵥ εi.ofLp) =
      εi.ofLp ⬝ᵥ ((Agᵀ * lyapMat P T * Ag) *ᵥ εi.ofLp) - εi.ofLp ⬝ᵥ (P *ᵥ εi.ofLp)
    rw [hcongr]
  have hdiff_le : multiLyapTerm P g i - multiLyapTerm P x_ε i ≤ -σ * ‖εi‖ ^ 2 :=
    hterm_diff ▸ jumpLMI_quad_le hP.isHermitian hσ εi
  have hsum_diff : multiLyapFun N P g - multiLyapFun N P x_ε =
      multiLyapTerm P g i - multiLyapTerm P x_ε i := by
    rw [multiLyapFun_def, multiLyapFun_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i (fun m _ hm ↦ by rw [hother m hm, sub_self]) ?_
    intro hi; exact (hi (Finset.mem_univ i)).elim
  have hmax_pos : 0 < lyapMaxEig P T := lyapMaxEig_multiHorizon_pos N hc hcd hP
  have hupper : multiLyapTerm P x_ε i ≤ lyapMaxEig P T * ‖εi‖ ^ 2 := by
    rw [multiLyapTerm_def, htim_pre]
    exact lyapQuad_le_lyapMaxEig_mul_norm_sq P ⟨le_rfl, hT⟩ εi
  have hdiv : multiLyapTerm P x_ε i / lyapMaxEig P T ≤ ‖εi‖ ^ 2 :=
    (div_le_iff₀ hmax_pos).mpr (mul_comm (lyapMaxEig P T) (‖εi‖ ^ 2) ▸ hupper)
  have hsc : (σ / lyapMaxEig P T) * multiLyapTerm P x_ε i ≤ σ * ‖εi‖ ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hσ.1.le
  exact ⟨hsum_diff ▸ hdiff_le, by linarith, hother⟩

/-- Full piecewise jump decrease bound under `P ≻ 0` and `-jumpLMI c d μ (multiHorizon N c d) P ≻ 0`
exhibiting a positive decrease constant `σ ∈ (0, sigmaMax]` across all protocol stages `k : Fin 6`
and child nodes `i : Fin N`. -/
theorem exists_sigma_multiLyapFun_jumps {N : ℕ} {c d μ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef) :
    ∃ σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian),
      ∀ (i : Fin N) (k : Fin 6) (x_ε : MultiAgentErrorSpace N),
        x_ε ∈ multiInitSet N c d → x_ε ∈ multiErrorJumpSetPiece N c d i k →
        IsMultiErrorConsistent x_ε →
        let g := multiErrorJumpMapPiece N c d μ i k x_ε
        if k.1 < 5 then multiLyapFun N P g - multiLyapFun N P x_ε ≤ 0
        else multiLyapFun N P g - multiLyapFun N P x_ε ≤ -σ * ‖multiErrVec x_ε i‖ ^ 2 := by
  have hσ_pos : 0 < sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian := sigmaMax_pos ⟨hP, hLMI⟩
  refine ⟨sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian, ⟨hσ_pos, le_rfl⟩,
    fun i k x_ε hxM hxD hC ↦ ?_⟩
  dsimp only; split_ifs with hk
  · exact (multiLyapFun_jump_eq_of_lt_five c d μ P x_ε i hk).le
  · obtain rfl : k = 5 := Fin.ext (by omega)
    exact (multiLyapFun_jump6_sub_le hc hcd hP ⟨hσ_pos, le_rfl⟩ hxM hxD hC).1

end JumpDecrease

/-! ### 4. Round-Robin Cycle Contraction, Global Attractivity, and Clock/Rate Synchronization -/

section GlobalAttractivityAndSync

private lemma multiErrorSched_mem_pair {N : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : MultiAgentErrorSpace N} (hsync : IsTimerSynced N c d (multiBaseState ξ)) (j : ℕ) :
    let σ := multiErrorSched N c d μ ξ
    (σ j, j) ∈ Dynamics.eventTimeDomain σ ∧ (σ (j + 1), j) ∈ Dynamics.eventTimeDomain σ := by
  intro σ; obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  have hnn := (multiErrorSeq_synced_step hc hcd μ hs₀ j).1.2.2.2.1.1
  have hstep : σ (j + 1) = σ j + multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ j)) := rfl
  exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩

private lemma multiErrorSched_nonneg {N : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : MultiAgentErrorSpace N} (hsync : IsTimerSynced N c d (multiBaseState ξ)) (j : ℕ) :
    0 ≤ multiErrorSched N c d μ ξ j := by
  obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    have hnn := (multiErrorSeq_synced_step hc hcd μ hs₀ k).1.2.2.2.1.1
    change 0 ≤ multiErrorSched N c d μ ξ k + _; linarith

private lemma multiErrorSched_le_mul_d {N : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : MultiAgentErrorSpace N} (hsync : IsTimerSynced N c d (multiBaseState ξ)) (j : ℕ) :
    multiErrorSched N c d μ ξ j ≤ (j : ℝ) * d := by
  obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  induction j with
  | zero => simp; rfl
  | succ k ih =>
    have hτ := (multiErrorSeq_synced_step hc hcd μ hs₀ k).1.2.2.2.1.2
    have hle : multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ k)) ≤ d := by
      split_ifs at hτ <;> linarith
    change multiErrorSched N c d μ ξ k + _ ≤ _; push_cast; linarith

private lemma multiErrorFlowStep_isMultiErrorConsistent {N : ℕ} {c d : ℝ} (hc : 0 ≤ c)
    (hcd : c ≤ d) (μ : ℝ) {ξ : MultiAgentErrorSpace N}
    (hsync : IsTimerSynced N c d (multiBaseState ξ)) (hC₀ : IsMultiErrorConsistent ξ) (j : ℕ) :
    let z := multiErrorSeq N c d μ ξ j
    IsMultiErrorConsistent (multiErrorFlowStep z (multiTimerCoord (multiBaseState z))) := by
  intro z; have hcomp := isCompleteSolution_multiErrorTraj hc hcd μ hsync
  have htr0 : multiErrorTraj N c d μ ξ (0, 0) = ξ := by
    change multiErrorFlowStep ξ (0 - 0) = ξ; rw [sub_self, multiErrorFlowStep_zero]
  have hinv := isForwardInvariant_isMultiErrorConsistent N c d μ hcomp.1 hcomp.2.zero_mem
    (htr0.symm ▸ hC₀) (multiErrorSched_mem_pair hc hcd μ hsync j).2
  have htrw : multiErrorTraj N c d μ ξ (multiErrorSched N c d μ ξ (j + 1), j) =
      multiErrorFlowStep z (multiTimerCoord (multiBaseState z)) := by
    change multiErrorFlowStep z (multiErrorSched N c d μ ξ j + _ - _) = _; rw [add_sub_cancel_left]
  rwa [htrw] at hinv

private lemma multiLyapTerm_seq_step_bounds {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {ξ : MultiAgentErrorSpace N} {ℓ₀ : Fin N} {p₀ : Fin 6}
    (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (multiBaseState ξ)) (hC₀ : IsMultiErrorConsistent ξ)
    {j : ℕ} (hwM : multiErrorFlowStep (multiErrorSeq N c d μ ξ j)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ j))) ∈ multiInitSet N c d)
    (i : Fin N) :
    let η := 1 - σ / lyapMaxEig P (multiHorizon N c d)
    multiLyapTerm P (multiErrorSeq N c d μ ξ (j + 1)) i ≤
        multiLyapTerm P (multiErrorSeq N c d μ ξ j) i ∧
      (activeAgentIdx ℓ₀ p₀ j = i → activeStage p₀ j = 5 →
        multiLyapTerm P (multiErrorSeq N c d μ ξ (j + 1)) i ≤
          η * multiLyapTerm P (multiErrorSeq N c d μ ξ j) i) := by
  intro η; obtain ⟨_, hwD, hnext⟩ := multiErrorSeq_synced_step hc hcd μ hs₀ j
  set z := multiErrorSeq N c d μ ξ j
  set w := multiErrorFlowStep z (multiTimerCoord (multiBaseState z))
  have hwC := multiErrorFlowStep_isMultiErrorConsistent hc hcd μ ⟨ℓ₀, p₀, hs₀⟩ hC₀ j
  have hflow_eq := multiLyapTerm_multiErrorFlowStep P z (multiTimerCoord (multiBaseState z)) i
  have hη := one_sub_div_lyapMaxEig_mem_Ico ⟨hP, hLMI⟩ (multiHorizon_nonneg N hc hcd) hσ
  rw [hnext]; by_cases hp5 : (activeStage p₀ j).1 < 5
  · refine ⟨?_, fun _ hp_eq ↦ by rw [hp_eq] at hp5; omega⟩
    rw [multiLyapTerm_jump_eq_of_lt_five c d μ P w (activeAgentIdx ℓ₀ p₀ j) i hp5, hflow_eq]
  · have hp_eq : activeStage p₀ j = 5 := Fin.ext (by omega)
    rw [hp_eq] at hwD ⊢; have hj6 := multiLyapFun_jump6_sub_le hc hcd hP hσ hwM hwD hwC
    by_cases hi : i = activeAgentIdx ℓ₀ p₀ j
    · rw [← hi] at hj6 ⊢
      have hcontr : multiLyapTerm P (multiErrorJumpMapPiece N c d μ i 5 w) i ≤
          η * multiLyapTerm P z i := hflow_eq ▸ hj6.2.1
      exact ⟨hcontr.trans (by nlinarith [hη.2, multiLyapTerm_nonneg hP z i]), fun _ _ ↦ hcontr⟩
    · exact ⟨by rw [hj6.2.2 i hi, hflow_eq], fun hℓi _ ↦ (hi hℓi.symm).elim⟩

private lemma multiLyapTerm_seq_antitone_from {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {ξ : MultiAgentErrorSpace N} {ℓ₀ : Fin N} {p₀ : Fin 6}
    (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (multiBaseState ξ)) (hC₀ : IsMultiErrorConsistent ξ)
    {j₀ : ℕ} (hwM : ∀ m ≥ j₀, multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) ∈ multiInitSet N c d)
    {a b : ℕ} (hj₀ : j₀ ≤ a) (hab : a ≤ b) (i : Fin N) :
    multiLyapTerm P (multiErrorSeq N c d μ ξ b) i ≤
      multiLyapTerm P (multiErrorSeq N c d μ ξ a) i := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hab with hak | rfl
    · exact (multiLyapTerm_seq_step_bounds hc hcd hP hLMI hσ hs₀ hC₀
        (hwM k (hj₀.trans hak)) i).1.trans (ih hak)
    · exact le_rfl

/-- Over every complete `6 * N`-jump round-robin cycle starting at an initialized epoch `k₀`,
each child Lyapunov term `multiLyapTerm P · i` contracts by at least
`1 - σ / lyapMaxEig P (multiHorizon N c d)`. -/
theorem multiLyapTerm_cycle_le {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {ξ : MultiAgentErrorSpace N} {ℓ₀ : Fin N} {p₀ : Fin 6}
    (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (multiBaseState ξ)) (hC₀ : IsMultiErrorConsistent ξ)
    {k₀ : ℕ} (hwM : ∀ m ≥ k₀, multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) ∈ multiInitSet N c d)
    (i : Fin N) :
    multiLyapTerm P (multiErrorSeq N c d μ ξ (k₀ + 6 * N)) i ≤
      (1 - σ / lyapMaxEig P (multiHorizon N c d)) *
        multiLyapTerm P (multiErrorSeq N c d μ ξ k₀) i := by
  have hη := (one_sub_div_lyapMaxEig_mem_Ico ⟨hP, hLMI⟩ (multiHorizon_nonneg N hc hcd) hσ).1
  obtain ⟨m, hkm, hmlt, hmℓ, hmp⟩ := exists_jump6_in_cycle ℓ₀ p₀ k₀ i
  have h1 := multiLyapTerm_seq_antitone_from hc hcd hP hLMI hσ hs₀ hC₀ hwM
    (Nat.le_succ_of_le hkm) hmlt i
  have h2 := (multiLyapTerm_seq_step_bounds hc hcd hP hLMI hσ hs₀ hC₀ (hwM m hkm) i).2 hmℓ hmp
  have h3 := multiLyapTerm_seq_antitone_from hc hcd hP hLMI hσ hs₀ hC₀ hwM le_rfl hkm i
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hη))

private lemma multiLyapFun_seq_le_pow_from {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {ξ : MultiAgentErrorSpace N} {ℓ₀ : Fin N} {p₀ : Fin 6}
    (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (multiBaseState ξ)) (hC₀ : IsMultiErrorConsistent ξ)
    {j₀ : ℕ} (hwM : ∀ m ≥ j₀, multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) ∈ multiInitSet N c d)
    {j : ℕ} (hj : j₀ ≤ j) :
    multiLyapFun N P (multiErrorSeq N c d μ ξ j) ≤
      (1 - σ / lyapMaxEig P (multiHorizon N c d)) ^ ((j - j₀) / (6 * N)) *
        multiLyapFun N P (multiErrorSeq N c d μ ξ j₀) := by
  set η := 1 - σ / lyapMaxEig P (multiHorizon N c d)
  have hη := (one_sub_div_lyapMaxEig_mem_Ico ⟨hP, hLMI⟩ (multiHorizon_nonneg N hc hcd) hσ).1
  have hcyc (q : ℕ) : multiLyapFun N P (multiErrorSeq N c d μ ξ (j₀ + q * (6 * N))) ≤
      η ^ q * multiLyapFun N P (multiErrorSeq N c d μ ξ j₀) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show j₀ + (q + 1) * (6 * N) = (j₀ + q * (6 * N)) + 6 * N by ring, pow_succ', mul_assoc]
      have hsum : multiLyapFun N P (multiErrorSeq N c d μ ξ ((j₀ + q * (6 * N)) + 6 * N)) ≤
          η * multiLyapFun N P (multiErrorSeq N c d μ ξ (j₀ + q * (6 * N))) := by
        rw [multiLyapFun_def, multiLyapFun_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ multiLyapTerm_cycle_le hc hcd hP hLMI hσ hs₀ hC₀
          (fun m hm ↦ hwM m (by omega)) i
      exact hsum.trans (mul_le_mul_of_nonneg_left ih hη)
  have hqj : j₀ + (j - j₀) / (6 * N) * (6 * N) ≤ j := by
    have hdiv := Nat.div_mul_le_self (j - j₀) (6 * N); omega
  have hmono : multiLyapFun N P (multiErrorSeq N c d μ ξ j) ≤
      multiLyapFun N P (multiErrorSeq N c d μ ξ (j₀ + (j - j₀) / (6 * N) * (6 * N))) := by
    rw [multiLyapFun_def, multiLyapFun_def]
    exact Finset.sum_le_sum fun i _ ↦
      multiLyapTerm_seq_antitone_from hc hcd hP hLMI hσ hs₀ hC₀ hwM (by omega) hqj i
  exact hmono.trans (hcyc ((j - j₀) / (6 * N)))

/-- Along any hybrid solution `(E_dom, φ)` of `multiAgentErrorHybridSystem N c d μ` starting at
`(0, 0) ∈ E_dom` in `multiInitSet N c d` with phase-synchronized timers and error-coordinate
consistency, `multiLyapFun N P (φ (t, j))` decays geometrically by
`(1 - σ / lyapMaxEig P (multiHorizon N c d)) ^ (j / (6 * N))` over completed `6 * N`-jump cycles. -/
theorem multiLyapFun_le_pow_of_isSolution {N : ℕ} {c d μ σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian))
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom φ)
    (hM₀ : φ (0, 0) ∈ multiInitSet N c d)
    (hsync : IsTimerSynced N c d (multiBaseState (φ (0, 0))))
    (hC₀ : IsMultiErrorConsistent (φ (0, 0))) {t : ℝ} {j : ℕ} (htj : (t, j) ∈ E_dom) :
    multiLyapFun N P (φ (t, j)) ≤
      (1 - σ / lyapMaxEig P (multiHorizon N c d)) ^ (j / (6 * N)) *
        multiLyapFun N P (φ (0, 0)) := by
  set ξ := φ (0, 0); obtain ⟨_, heq⟩ := eq_multiErrorTraj_of_isSolution hc hcd μ hsync hsol rfl
  obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  have hcomp := isCompleteSolution_multiErrorTraj hc hcd μ ⟨ℓ₀, p₀, hs₀⟩
  have htr0 : multiErrorTraj N c d μ ξ (0, 0) = ξ := by
    change multiErrorFlowStep ξ (0 - 0) = ξ; rw [sub_self, multiErrorFlowStep_zero]
  have hwM : ∀ m ≥ 0, multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) ∈ multiInitSet N c d := by
    intro m _; have hinv := isForwardInvariant_multiInitSet hc hcd μ hcomp.1 hcomp.2.zero_mem
      (htr0.symm ▸ hM₀) (multiErrorSched_mem_pair hc hcd μ ⟨ℓ₀, p₀, hs₀⟩ m).2
    have htrw : multiErrorTraj N c d μ ξ (multiErrorSched N c d μ ξ (m + 1), m) =
        multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
          (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) := by
      change multiErrorFlowStep _ (multiErrorSched N c d μ ξ m + _ - _) = _
      rw [add_sub_cancel_left]
    rwa [htrw] at hinv
  rw [heq (t, j) htj]
  change multiLyapFun N P
    (multiErrorFlowStep (multiErrorSeq N c d μ ξ j) (t - multiErrorSched N c d μ ξ j)) ≤ _
  rw [multiLyapFun_multiErrorFlowStep]
  have hle := multiLyapFun_seq_le_pow_from hc hcd hP hLMI hσ hs₀ hC₀ hwM (Nat.zero_le j)
  rwa [Nat.sub_zero] at hle

/-- Global attractivity of `multiSyncSet N c d` for `multiAgentErrorHybridSystem N c d μ` from
arbitrary phase-synchronized, error-consistent initial states (including arbitrary uninitialized
timestamp memory buffers `m^R, m^S`) whenever `0 < c`, `c ≤ d`, `P ≻ 0`, and
`-jumpLMI c d μ (multiHorizon N c d) P ≻ 0`. -/
theorem thm_multiAgent_globallyAttractive {N : ℕ} {c d μ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef) :
    IsGloballyAttractiveOn (multiAgentErrorHybridSystem N c d μ) (multiSyncSet N c d)
      {x_ε | IsTimerSynced N c d (multiBaseState x_ε) ∧ IsMultiErrorConsistent x_ε} := by
  intro E_dom φ hmax ⟨hsync, hC₀⟩
  obtain ⟨hdom, heq, hcomp⟩ :=
    isComplete_of_isMaximalSolution_multiAgentError hc.le hcd μ hmax hsync
  refine ⟨hcomp, fun ε hε ↦ ?_⟩; obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  have h6N : 0 < 6 * N := Nat.mul_pos (by decide) (Nat.zero_lt_of_lt ℓ₀.2)
  set ξ := φ (0, 0); set sched := multiErrorSched N c d μ ξ
  obtain ⟨Tstar, _, _, hM_ev⟩ :=
    eventually_mem_multiInitSet_of_isMaximalSolution hc hcd μ hmax ⟨ℓ₀, p₀, hs₀⟩
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge Tstar
  have hwM : ∀ m ≥ j₀, multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m))) ∈ multiInitSet N c d := by
    intro m hm
    have hmemE : (sched (m + 1), m) ∈ E_dom :=
      hdom ▸ (multiErrorSched_mem_pair hc.le hcd μ ⟨ℓ₀, p₀, hs₀⟩ m).2
    have hge : Tstar ≤ sched (m + 1) + (m : ℝ) := by
      have hnn := multiErrorSched_nonneg hc.le hcd μ ⟨ℓ₀, p₀, hs₀⟩ (m + 1)
      have hm_ge : (j₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    have hM := heq _ hmemE ▸ hM_ev hmemE hge
    change multiErrorFlowStep (multiErrorSeq N c d μ ξ m)
      (sched m + multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ m)) - sched m) ∈ _ at hM
    rwa [add_sub_cancel_left] at hM
  set σ := sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian
  have hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (multiHorizon N c d) P hP.isHermitian) :=
    ⟨sigmaMax_pos ⟨hP, hLMI⟩, le_rfl⟩
  set η := 1 - σ / lyapMaxEig P (multiHorizon N c d)
  have hη := one_sub_div_lyapMaxEig_mem_Ico ⟨hP, hLMI⟩ (multiHorizon_nonneg N hc.le hcd) hσ
  set α₁ := lyapMinEig P (multiHorizon N c d)
  have hα₁ : 0 < α₁ := lyapMinEig_multiHorizon_pos N hc.le hcd hP
  set C₀ := multiLyapFun N P (multiErrorSeq N c d μ ξ j₀) / α₁
  have htend : Filter.Tendsto (fun q : ℕ ↦ η ^ q * C₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2).mul_const C₀
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  set J : ℕ := j₀ + Q * (6 * N); refine ⟨(d + 1) * (J : ℝ) + d, fun t j htj hT_le ↦ ?_⟩
  have hd_pos : 0 < d := hc.trans_le hcd
  have ht_le : t ≤ ((j + 1 : ℕ) : ℝ) * d :=
    (hdom ▸ htj : (t, j) ∈ Dynamics.eventTimeDomain sched).2.trans
      (multiErrorSched_le_mul_d hc.le hcd μ ⟨ℓ₀, p₀, hs₀⟩ (j + 1))
  have hJ_le_j : J ≤ j := by
    rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring] at ht_le
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (a := d + 1) (by linarith) (by linarith))
  have hj₀_le : j₀ ≤ j := Nat.le_trans (Nat.le_add_right _ _) hJ_le_j
  have hQ_le : Q ≤ (j - j₀) / (6 * N) := (Nat.le_div_iff_mul_le h6N).mpr (by omega)
  have hstate : φ (t, j) ∈ multiErrorStateSet N c d :=
    IsTimerSynced.mem_multiStateSet hc.le hcd
      (isForwardInvariant_isTimerSynced hc.le hcd μ hmax.1 hmax.2.1 ⟨ℓ₀, p₀, hs₀⟩ htj)
  have hray := lyapMinEig_mul_infDist_sq_le_multiLyapFun P hstate
  have hV_eq : multiLyapFun N P (φ (t, j)) = multiLyapFun N P (multiErrorSeq N c d μ ξ j) := by
    rw [heq _ htj]; exact multiLyapFun_multiErrorFlowStep N P _ _
  have hV_le := multiLyapFun_seq_le_pow_from hc.le hcd hP hLMI hσ hs₀ hC₀ hwM hj₀_le
  have hdist_sq : (Metric.infDist (φ (t, j)) (multiSyncSet N c d)) ^ 2 ≤
      η ^ ((j - j₀) / (6 * N)) * C₀ := by
    rw [← le_div_iff₀' hα₁, hV_eq] at hray
    exact hray.trans (by dsimp only [C₀]; rw [← mul_div_assoc]; exact
      div_le_div_of_nonneg_right hV_le hα₁.le)
  have hlt_sq := hdist_sq.trans_lt (hQ _ hQ_le)
  nlinarith [Metric.infDist_nonneg (x := φ (t, j)) (s := multiSyncSet N c d)]

/-- Synchronization of all `N` child clocks and clock rates to the reference node `R`: for `0 < c`,
`c ≤ d`, `P ≻ 0`, and `-jumpLMI c d μ (multiHorizon N c d) P ≻ 0`, every maximal solution
`(E_dom, ψ)` of `multiAgentHybridSystem N c d μ` from any timer-synchronized initial state (with
arbitrary initial clocks, clock rates, and timestamp memory buffers) is complete and drives
`|τ_R - τ_{S_i}| → 0` and `|a_R - a_i| → 0` simultaneously for all `i : Fin N` as `t + j → ∞`. -/
theorem multiAgent_clock_and_rate_sync {N : ℕ} {c d μ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hP : P.PosDef)
    (hLMI : (-jumpLMI c d μ (multiHorizon N c d) P).PosDef)
    {E_dom : Set (ℝ × ℕ)} {ψ : ℝ × ℕ → MultiAgentSpace N}
    (hmax : IsMaximalSolution (multiAgentHybridSystem N c d μ) E_dom ψ)
    (hsync : IsTimerSynced N c d (ψ (0, 0))) :
    Dynamics.IsCompleteHybridTimeDomain E_dom ∧
      ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
        (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → ∀ i : Fin N,
          |tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i| < ε ∧
            |aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i| < ε := by
  have hmax_err := isMaximalSolution_liftMultiToErrorState hmax
  obtain ⟨hcomp, hattr⟩ := thm_multiAgent_globallyAttractive hc hcd hP hLMI hmax_err
    ⟨hsync, isMultiErrorConsistent_liftMultiToErrorState (ψ (0, 0))⟩
  refine ⟨hcomp, fun ε hε ↦ ?_⟩; obtain ⟨T, hT⟩ := hattr ε hε
  refine ⟨T, fun t j htj hge i ↦ ?_⟩
  have hdist_lt : Metric.infDist (liftMultiToErrorState (ψ (t, j))) (multiSyncSet N c d) < ε :=
    hT htj hge
  have hstate : liftMultiToErrorState (ψ (t, j)) ∈ multiErrorStateSet N c d :=
    IsTimerSynced.mem_multiStateSet hc.le hcd
      (isForwardInvariant_isTimerSynced hc.le hcd μ hmax_err.1 hmax_err.2.1 hsync htj)
  have hsum_lt : ∑ m : Fin N, ‖multiErrVec (liftMultiToErrorState (ψ (t, j))) m‖ ^ 2 < ε ^ 2 := by
    rw [← infDist_multiSyncSet_sq_eq_sum hstate]
    nlinarith [Metric.infDist_nonneg (x := liftMultiToErrorState (ψ (t, j)))
      (s := multiSyncSet N c d)]
  have hterm_le : ‖multiErrVec (liftMultiToErrorState (ψ (t, j))) i‖ ^ 2 ≤
      ∑ m : Fin N, ‖multiErrVec (liftMultiToErrorState (ψ (t, j))) m‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun m : Fin N ↦ ‖multiErrVec (liftMultiToErrorState (ψ (t, j))) m‖ ^ 2)
      (fun m _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hnorm_sq : ‖multiErrVec (liftMultiToErrorState (ψ (t, j))) i‖ ^ 2 =
      (tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i) ^ 2 +
        (aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      multiErrVec_liftMultiToErrorState_zero, multiErrVec_liftMultiToErrorState_one]
  have hlt := hnorm_sq ▸ hterm_le.trans_lt hsum_lt
  have hs0 := sq_abs (tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i)
  have hs1 := sq_abs (aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i)
  exact ⟨by nlinarith [abs_nonneg (tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i),
      sq_nonneg (aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i)],
    by nlinarith [abs_nonneg (aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i),
      sq_nonneg (tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i)]⟩

end GlobalAttractivityAndSync

end Papers.arxiv_2210_10185
