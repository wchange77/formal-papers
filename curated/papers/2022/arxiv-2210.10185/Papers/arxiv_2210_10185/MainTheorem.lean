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

public import PaperLib.Dynamics.HybridSystem.Lyapunov
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2210_10185.TwoAgentInvariance

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Lyapunov Stability Analysis, Repaired Quantitative Bounds, and Clock Synchronization

Section 5 (, lines 1553–2043) and Problem 2.1 (, lines 653–655)
of Guarro and Sanfelice (`arXiv:2210.10185v1`):
* Sandwich bounds (`\eqref{eqn:lyap_fun}`, `\eqref{eqn:v_bounds}`): `lyapFun`, `lyapFun_nonneg`,
  `continuous_lyapFun`, `lyapMinEig_mul_infDist_sq_le_lyapFun`,
  `lyapFun_le_lyapMaxEig_mul_infDist_sq`.
* Flow bounds: `lyapFunGrad`, `hasGradientAt_lyapFun`,
  `gradient_lyapFun_eq`, `inner_gradient_lyapFun_eq`, `gammaPaper_nonneg`,
  `inner_gradient_lyapFun_eq_zero_of_mem_flowSet2`,
  `inner_gradient_lyapFun_le_gammaPaper_mul_norm_sq`, `inner_gradient_lyapFun_le_of_mem_flowSet1`,
  `inner_gradient_lyapFun_le_of_mem_flowSet`, `lem_V_flows_alpha2_counterexample` (lines 1593–1752).
* Jump bounds: `lyapFun_jump_eq_of_lt_five`, `lyapFun_jump6_sub_eq`,
  `lyapFun_jump6_sub_le`, `lyapFun_jump6_le_mul`, `lem_V_jumps_inconsistent_counterexample`.
* Convergence (, `\eqref{eqn:bound_phi}`, ): `etaRate`, `rhoRate`,
  `mu_pos_of_isJumpLyapunovMatrix`, `thm_unfloored_bound_counterexample` (line 2030),
  `thm_twoAgent_bound_of_mem_initSet`, `thm_twoAgent_tendsto_of_mem_initSet`,
  `thm_twoAgent_globallyAttractive`, `twoAgent_clock_and_rate_sync`.
-/

@[expose] public section
namespace Papers.arxiv_2210_10185
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Candidate Lyapunov Function and Quadratic Sandwich Bounds -/
section LyapunovFunction
/-- Candidate Lyapunov function `V(x_ε)` on `TwoAgentErrorSpace` at horizon `rFun c d τ p q`. -/
noncomputable def lyapFun (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : TwoAgentErrorSpace) : ℝ
    := lyapQuad P (rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε)) (qCoord
    (baseState x_ε))) (errVec x_ε)
theorem lyapFun_def (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : TwoAgentErrorSpace) : lyapFun c
    d P x_ε = lyapQuad P (rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε)) (qCoord
    (baseState x_ε))) (errVec x_ε) := rfl
private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
private lemma entry_zero_zero_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) : 0 < P 0 0 := by
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hP.dotProduct_mulVec_pos
    (x := Pi.single 0 1) fun hz ↦ by have h0 := congrFun hz 0; simp at h0
/-- Nonnegativity of `lyapFun c d P x_ε` whenever `P` is positive definite. -/
theorem lyapFun_nonneg (c d : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (x_ε :
    TwoAgentErrorSpace) : 0 ≤ lyapFun c d P x_ε := (lyapMat_posDef hP
    _).posSemidef.dotProduct_mulVec_nonneg (errVec x_ε).ofLp
/-- Continuity of `lyapFun c d P` on `TwoAgentErrorSpace`. -/
theorem continuous_lyapFun (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (lyapFun c d P) :=
    by
  let rFn (x_ε : TwoAgentErrorSpace) := rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState
    x_ε)) (qCoord (baseState x_ε))
  have hfun : lyapFun c d P = fun x_ε ↦ P 0 0 * (errVec x_ε 0 + errVec x_ε 1 * rFn x_ε) ^ 2 + (P 0
    1 + P 1 0) * errVec x_ε 1 * (errVec x_ε 0 + errVec x_ε 1 * rFn x_ε) + P 1 1 * (errVec x_ε 1) ^
    2 := by
    funext x_ε; rw [lyapFun_def, lyapQuad_def, lyapMat_def, exp_smul_driftMat, mat2_transpose]
    rw [show P = mat2 (P 0 0) (P 0 1) (P 1 0) (P 1 1) by ext i j; fin_cases i <;> fin_cases j <;>
      simp, mat2_mul, mat2_mul]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    change errVec x_ε 0 * _ + errVec x_ε 1 * _ = _; ring
  have he (i : Fin 2) : Continuous fun x_ε : TwoAgentErrorSpace ↦ errVec x_ε i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_errVec
  have hr : Continuous rFn := ((continuous_timerCoord.comp continuous_baseState).mul
    (continuous_const.add ((continuous_const.mul (continuous_const.sub (continuous_qCoord.comp
    continuous_baseState))).mul continuous_const))).add (continuous_const.mul (continuous_const.sub
    (continuous_pCoord.comp continuous_baseState)))
  have hu := (he 0).add ((he 1).mul hr)
  exact hfun ▸ (((continuous_const.mul (hu.pow 2)).add ((continuous_const.mul (he 1)).mul hu)).add
    (continuous_const.mul ((he 1).pow 2)))
private lemma rFun_mem_Icc_of_mem_flowUnionJump {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) {x_ε :
    TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) : x_ε ∈
    twoAgentErrorStateSet d ∧ rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε))
    (qCoord (baseState x_ε)) ∈ Set.Icc 0 (6 * d) := by
  rcases (flowUnionJump_eq_flowSet hc.le (hc.le.trans hcd)).subset hx with ⟨hS, hq0, hτc⟩ | ⟨hS, h⟩
  · exact ⟨hS, rFun_mem_Icc hc hcd hS.2.1 (Or.inl ⟨hq0, hτc⟩)⟩
  · exact ⟨hS, rFun_mem_Icc hc hcd hS.2.1 (Or.inr h)⟩
/-- Lower quadratic sandwich bound `lyapMinEig P (6 * d) * infDist(x_ε, syncSet d)² ≤ lyapFun`. -/
theorem lyapMinEig_mul_infDist_sq_le_lyapFun {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (P : Matrix (Fin
    2) (Fin 2) ℝ) {x_ε : TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorFlowSet c d ∪
    twoAgentErrorJumpSet d) : lyapMinEig P (6 * d) * (Metric.infDist x_ε (syncSet d)) ^ 2 ≤ lyapFun
    c d P x_ε := by
  obtain ⟨hS, hr⟩ := rFun_mem_Icc_of_mem_flowUnionJump hc hcd hx
  rw [infDist_syncSet_eq_norm (hc.le.trans hcd) hS]
  exact lyapMinEig_mul_norm_sq_le_lyapQuad P hr (errVec x_ε)
/-- Upper quadratic sandwich bound `lyapFun ≤ lyapMaxEig P (6 * d) * infDist(x_ε, syncSet d)²`. -/
theorem lyapFun_le_lyapMaxEig_mul_infDist_sq {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (P : Matrix (Fin
    2) (Fin 2) ℝ) {x_ε : TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorFlowSet c d ∪
    twoAgentErrorJumpSet d) : lyapFun c d P x_ε ≤ lyapMaxEig P (6 * d) * (Metric.infDist x_ε
    (syncSet d)) ^ 2 := by
  obtain ⟨hS, hr⟩ := rFun_mem_Icc_of_mem_flowUnionJump hc hcd hx
  rw [infDist_syncSet_eq_norm (hc.le.trans hcd) hS]
  exact lyapQuad_le_lyapMaxEig_mul_norm_sq P hr (errVec x_ε)
end LyapunovFunction

/-! ### 2. Continuous-Time Gradient, Flow Derivative Bounds, and Denominator Counterexample -/
section FlowDerivative
private noncomputable def errCoordCLM (i : Fin 2) : TwoAgentErrorSpace →L[ℝ] ℝ := (PiLp.proj (𝕜 :=
    ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace)
private noncomputable def baseCoordCLM (k : Fin 19) : TwoAgentErrorSpace →L[ℝ] ℝ := (PiLp.proj (𝕜
    := ℝ) 2 (fun _ : Fin 19 ↦ ℝ) k).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace)
private lemma errCoordCLM_apply (i : Fin 2) (y : TwoAgentErrorSpace) : errCoordCLM i y = errVec y i
    := rfl
private lemma baseCoordCLM_4 (y : TwoAgentErrorSpace) : baseCoordCLM 4 y = timerCoord (baseState y)
    := rfl
private lemma baseCoordCLM_17 (y : TwoAgentErrorSpace) : baseCoordCLM 17 y = pCoord (baseState y)
    := rfl
private lemma baseCoordCLM_18 (y : TwoAgentErrorSpace) : baseCoordCLM 18 y = qCoord (baseState y)
    := rfl
private lemma inner_mkErrorState_sparse (a b gτ gp gq : ℝ) (y : TwoAgentErrorSpace) : ⟪mkErrorState
    (WithLp.toLp 2 ![a, b]) (mkTwoAgentState 0 0 0 0 gτ 0 0 gp gq), y⟫_ℝ = a * errVec y 0 + b *
    errVec y 1 + gτ * timerCoord (baseState y) + gp * pCoord (baseState y) + gq * qCoord (baseState
    y) := by
  change ⟪(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)), y.ofLp.1⟫_ℝ + ⟪mkTwoAgentState 0 0 0
    0 gτ 0 0 gp gq, y.ofLp.2⟫_ℝ = _
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hval (i : Fin 19) : ⟪(mkTwoAgentState 0 0 0 0 gτ 0 0 gp gq) i, y.ofLp.2 i⟫_ℝ = (if i = 4
    then gτ * timerCoord (baseState y) else 0) + (if i = 17 then gp * pCoord (baseState y) else 0)
    + (if i = 18 then gq * qCoord (baseState y) else 0) := by
    fin_cases i <;> first
      | (change ⟪gτ, timerCoord (baseState y)⟫_ℝ = _; simp [mul_comm])
      | (change ⟪gp, pCoord (baseState y)⟫_ℝ = _; simp [mul_comm])
      | (change ⟪gq, qCoord (baseState y)⟫_ℝ = _; simp [mul_comm])
      | (change ⟪(0 : ℝ), _⟫_ℝ = _; simp)
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one]; change (errVec y 0 * a + errVec y 1 * b) + _ = _; ring
/-- Explicit gradient vector of `lyapFun c d P` at `x_ε` when `P` is symmetric. -/
noncomputable def lyapFunGrad (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (x_ε : TwoAgentErrorSpace) :
    TwoAgentErrorSpace :=
  let ε₀ := errVec x_ε 0; let ε₁ := errVec x_ε 1; let τ := timerCoord (baseState x_ε)
  let p := pCoord (baseState x_ε); let q := qCoord (baseState x_ε)
  let h := hFun c d q; let r := rFun c d τ p q; let u := ε₀ + ε₁ * r
  let g_ε₀ := 2 * P 0 0 * u + 2 * P 0 1 * ε₁; let g_r := g_ε₀ * ε₁
  mkErrorState (WithLp.toLp 2 ![g_ε₀, g_ε₀ * r + 2 * P 0 1 * u + 2 * P 1 1 * ε₁]) (mkTwoAgentState
    0 0 0 0 (g_r * h) 0 0 (-g_r * d) (-g_r * (τ * c⁻¹ * (d - c))))
/-- At every `x_ε`, `lyapFun c d P` admits gradient `lyapFunGrad c d P x_ε` for Hermitian `P`. -/
theorem hasGradientAt_lyapFun (c d : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (x_ε :
    TwoAgentErrorSpace) : HasGradientAt (lyapFun c d P) (lyapFunGrad c d P x_ε) x_ε := by
  let u_fn (y : TwoAgentErrorSpace) : ℝ := errCoordCLM 0 y + errCoordCLM 1 y * (baseCoordCLM 4 y *
    (1 + c⁻¹ * (1 - baseCoordCLM 18 y) * (d - c)) + d * (5 - baseCoordCLM 17 y))
  have hfun : lyapFun c d P = fun y ↦ P 0 0 * (u_fn y * u_fn y) + (2 * P 0 1 * errCoordCLM 1 y) *
    u_fn y + P 1 1 * (errCoordCLM 1 y * errCoordCLM 1 y) := by
    funext y; simp only [lyapFun_def, lyapQuad_eq hP, rFun_def, hFun_def, u_fn, errCoordCLM_apply,
      baseCoordCLM_4, baseCoordCLM_17, baseCoordCLM_18]; ring
  let dh : TwoAgentErrorSpace →L[ℝ] ℝ := (-(c⁻¹ * (d - c))) • baseCoordCLM 18
  have hh_fd : HasFDerivAt (fun y ↦ 1 + c⁻¹ * (1 - baseCoordCLM 18 y) * (d - c)) dh x_ε := by
    rw [show (fun y ↦ 1 + c⁻¹ * (1 - baseCoordCLM 18 y) * (d - c)) =
      fun y ↦ (1 + c⁻¹ * (d - c)) + (-(c⁻¹ * (d - c))) * baseCoordCLM 18 y by funext y; ring]
    exact ((baseCoordCLM 18).hasFDerivAt.const_mul _).const_add _
  let h_val := 1 + c⁻¹ * (1 - baseCoordCLM 18 x_ε) * (d - c)
  let dr := (baseCoordCLM 4 x_ε • dh + h_val • baseCoordCLM 4) + (-d) • baseCoordCLM 17
  have hr_fd : HasFDerivAt (fun y ↦ baseCoordCLM 4 y * (1 + c⁻¹ * (1 - baseCoordCLM 18 y) * (d -
    c)) + d * (5 - baseCoordCLM 17 y)) dr x_ε := by
    have hp_fd : HasFDerivAt (fun y ↦ d * (5 - baseCoordCLM 17 y)) ((-d) • baseCoordCLM 17) x_ε :=
      (show (fun y ↦ d * (5 - baseCoordCLM 17 y)) = fun y ↦ 5 * d + (-d) * baseCoordCLM 17 y by
        funext y; ring) ▸ ((baseCoordCLM 17).hasFDerivAt.const_mul (-d)).const_add (5 * d)
    exact ((baseCoordCLM 4).hasFDerivAt.mul hh_fd).add hp_fd
  let r_val := baseCoordCLM 4 x_ε * h_val + d * (5 - baseCoordCLM 17 x_ε)
  let du := errCoordCLM 0 + (errCoordCLM 1 x_ε • dr + r_val • errCoordCLM 1)
  have hu_fd : HasFDerivAt u_fn du x_ε := (errCoordCLM 0).hasFDerivAt.add ((errCoordCLM
    1).hasFDerivAt.mul hr_fd)
  let u_val := u_fn x_ε; let L1 := errCoordCLM 1
  have htotal : HasFDerivAt (lyapFun c d P) ((P 0 0 • (u_val • du + u_val • du) + ((2 * P 0 1 * L1
    x_ε) • du + u_val • ((2 * P 0 1) • L1))) + P 1 1 • (L1 x_ε • L1 + L1 x_ε • L1)) x_ε := hfun ▸
    (((hu_fd.mul hu_fd).const_mul (P 0 0)).add ((L1.hasFDerivAt.const_mul (2 * P 0 1)).mul
    hu_fd)).add ((L1.hasFDerivAt.mul L1.hasFDerivAt).const_mul (P 1 1))
  rw [hasGradientAt_iff_hasFDerivAt]; convert htotal using 1; ext y
  rw [InnerProductSpace.toDual_apply_apply, lyapFunGrad, inner_mkErrorState_sparse]
  simp only [add_apply, smul_apply, smul_eq_mul, du, dr, dh, u_val, u_fn, r_val, h_val, L1,
    rFun_def, hFun_def, errCoordCLM_apply, baseCoordCLM_4, baseCoordCLM_17, baseCoordCLM_18]; ring
/-- Gradient evaluation `∇ (lyapFun c d P) x_ε = lyapFunGrad c d P x_ε` for Hermitian `P`. -/
theorem gradient_lyapFun_eq (c d : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (x_ε :
    TwoAgentErrorSpace) : ∇ (lyapFun c d P) x_ε = lyapFunGrad c d P x_ε := (hasGradientAt_lyapFun c
    d hP x_ε).gradient
/-- Exact directional derivative of `lyapFun c d P` along `twoAgentErrorFlowMap`. -/
theorem inner_gradient_lyapFun_eq (c d : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (x_ε : TwoAgentErrorSpace) :
    let r := rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε)) (qCoord (baseState x_ε))
    let h := hFun c d (qCoord (baseState x_ε))
    ⟪∇ (lyapFun c d P) x_ε, twoAgentErrorFlowMap x_ε⟫_ℝ = (2 * P 0 0 * (errVec x_ε 1 * errVec x_ε 0
      + (errVec x_ε 1) ^ 2 * r) + 2 * P 0 1 * (errVec x_ε 1) ^ 2) * (1 - h) := by
  dsimp only; rw [gradient_lyapFun_eq c d hP x_ε, lyapFunGrad, inner_mkErrorState_sparse,
    errVec_twoAgentErrorFlowMap_zero, errVec_twoAgentErrorFlowMap_one,
    baseState_twoAgentErrorFlowMap, twoAgentFlowMap_def, timerCoord_mkTwoAgentState,
    pCoord_mkTwoAgentState, qCoord_mkTwoAgentState]; ring
/-- On `twoAgentErrorFlowSet2 d` (`q = 1`), the flow derivative of `lyapFun c d P` vanishes. -/
theorem inner_gradient_lyapFun_eq_zero_of_mem_flowSet2 (c : ℝ) {d : ℝ} {P : Matrix (Fin 2) (Fin 2)
    ℝ} (hP : P.IsHermitian) {x_ε : TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorFlowSet2 d) : ⟪∇
    (lyapFun c d P) x_ε, twoAgentErrorFlowMap x_ε⟫_ℝ = 0 := by
  rw [inner_gradient_lyapFun_eq c d hP x_ε, hx.2.1, hFun_def]; ring
/-- Nonnegativity of `gammaPaper P c d epsParam` whenever `P.PosDef` and `0 < epsParam`. -/
theorem gammaPaper_nonneg {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (c d : ℝ) {epsParam : ℝ}
    (heps : 0 < epsParam) : 0 ≤ gammaPaper P c d epsParam := by
  rw [gammaPaper_def]; exact mul_nonneg (abs_nonneg _) ((div_pos (mul_pos (entry_zero_zero_pos hP)
    heps) two_pos).le.trans (le_max_left ..))
/-- Norm bound `⟪∇V, F_ε⟫ ≤ gammaPaper P c d epsParam * ‖errVec x_ε‖²` on `C_{ε,1}`. -/
theorem inner_gradient_lyapFun_le_gammaPaper_mul_norm_sq {c d epsParam : ℝ} (hc : 0 < c) (hcd : c ≤
    d) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (heps : 0 < epsParam) {x_ε :
    TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorFlowSet1 c d) : ⟪∇ (lyapFun c d P) x_ε,
    twoAgentErrorFlowMap x_ε⟫_ℝ ≤ gammaPaper P c d epsParam * ‖errVec x_ε‖ ^ 2 := by
  rw [inner_gradient_lyapFun_eq c d hP.isHermitian x_ε, norm_sq_fin2, gammaPaper_def]
  set ε₀ := errVec x_ε 0; set ε₁ := errVec x_ε 1; set α := 2 * (c - d) / c
  set r := rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε)) (qCoord (baseState x_ε))
  have hr_mem : r ∈ Set.Icc 0 (6 * d) := rFun_mem_Icc hc hcd hx.1.2.1 (Or.inl ⟨hx.2.1, hx.2.2⟩)
  have h1h : 2 * (1 - hFun c d (qCoord (baseState x_ε))) = -|α| := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le : α ≤ 0), neg_neg,
      hx.2.1, hFun_def]; field_simp [hc.ne']; ring
  have hlhs : (2 * P 0 0 * (ε₁ * ε₀ + ε₁ ^ 2 * r) + 2 * P 0 1 * ε₁ ^ 2) * (1 - hFun c d (qCoord
    (baseState x_ε))) = -|α| * P 0 0 * (ε₁ * ε₀) - |α| * P 0 0 * r * ε₁ ^ 2 - |α| * P 0 1 * ε₁ ^ 2
    := by
    linear_combination (P 0 0 * (ε₁ * ε₀ + ε₁ ^ 2 * r) + P 0 1 * ε₁ ^ 2) * h1h
  rw [hlhs]; have hP00 : 0 < P 0 0 := entry_zero_zero_pos hP
  have hyoung : -ε₁ * ε₀ ≤ epsParam / 2 * ε₀ ^ 2 + 1 / (2 * epsParam) * ε₁ ^ 2 := by
    rw [← sub_nonneg, show epsParam / 2 * ε₀ ^ 2 + 1 / (2 * epsParam) * ε₁ ^ 2 - (-ε₁ * ε₀) =
      (epsParam * ε₀ + ε₁) ^ 2 / (2 * epsParam) by field_simp [heps.ne']; ring]; positivity
  have hm := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (abs_nonneg α) hP00.le)
  have hnn : 0 ≤ |α| * P 0 0 * (6 * d + r) * ε₁ ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg
    (abs_nonneg α) hP00.le) (by linarith [hc.le.trans hcd, hr_mem.1])) (sq_nonneg ε₁)
  set M := max (P 0 0 * epsParam / 2) ((P 0 0 * (6 * d) - P 0 1) + P 0 0 / (2 * epsParam))
  have hc0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left .. : _ ≤ M)
    (abs_nonneg α)) (sq_nonneg ε₀)
  have hc1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right .. : _ ≤ M)
    (abs_nonneg α)) (sq_nonneg ε₁)
  linarith [show |α| * P 0 0 * (epsParam / 2 * ε₀ ^ 2 + 1 / (2 * epsParam) * ε₁ ^ 2) -
    |α| * P 0 0 * (-ε₁ * ε₀) = |α| * (P 0 0 * epsParam / 2) * ε₀ ^ 2 +
    |α| * (P 0 0 / (2 * epsParam)) * ε₁ ^ 2 + |α| * P 0 0 * (ε₁ * ε₀) by ring,
    show |α| * P 0 0 * (6 * d + r) * ε₁ ^ 2 = |α| * (P 0 0 * (6 * d) - P 0 1) * ε₁ ^ 2 -
    (-|α| * P 0 0 * r * ε₁ ^ 2 - |α| * P 0 1 * ε₁ ^ 2) by ring]
/-- Bound `⟪∇V, F_ε⟫ ≤ (gammaPaper / lyapMinEig) * V` on `twoAgentErrorFlowSet1 c d`. -/
theorem inner_gradient_lyapFun_le_of_mem_flowSet1 {c d epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P
    : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (heps : 0 < epsParam) {x_ε : TwoAgentErrorSpace}
    (hx : x_ε ∈ twoAgentErrorFlowSet1 c d) : ⟪∇ (lyapFun c d P) x_ε, twoAgentErrorFlowMap x_ε⟫_ℝ ≤
    (gammaPaper P c d epsParam / lyapMinEig P (6 * d)) * lyapFun c d P x_ε := by
  have hr := rFun_mem_Icc hc hcd hx.1.2.1 (Or.inl ⟨hx.2.1, hx.2.2⟩)
  have hmin_pos : 0 < lyapMinEig P (6 * d) := lyapMinEig_pos hP (by linarith [hc.le.trans hcd])
  have hray := lyapMinEig_mul_norm_sq_le_lyapQuad P hr (errVec x_ε); rw [← lyapFun_def] at hray
  exact (inner_gradient_lyapFun_le_gammaPaper_mul_norm_sq hc hcd hP heps hx).trans
    ((mul_le_mul_of_nonneg_left ((le_div_iff₀ hmin_pos).mpr (by linarith)) (gammaPaper_nonneg hP c
    d heps)).trans_eq (by ring))
/-- Piecewise flow derivative bound across `twoAgentErrorFlowSet c d`. -/
theorem inner_gradient_lyapFun_le_of_mem_flowSet {c d epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P :
    Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (heps : 0 < epsParam) {x_ε : TwoAgentErrorSpace} (hx
    : x_ε ∈ twoAgentErrorFlowSet c d) : (x_ε ∈ twoAgentErrorFlowSet2 d ∧ ⟪∇ (lyapFun c d P) x_ε,
    twoAgentErrorFlowMap x_ε⟫_ℝ ≤ 0) ∨ (x_ε ∈ twoAgentErrorFlowSet1 c d ∧ ⟪∇ (lyapFun c d P) x_ε,
    twoAgentErrorFlowMap x_ε⟫_ℝ ≤ (gammaPaper P c d epsParam / lyapMinEig P (6 * d)) * lyapFun c d
    P x_ε) := hx.elim (fun hx1 ↦ Or.inr ⟨hx1, inner_gradient_lyapFun_le_of_mem_flowSet1 hc hcd hP
    heps hx1⟩) fun hx2 ↦ Or.inl ⟨hx2, (inner_gradient_lyapFun_eq_zero_of_mem_flowSet2 c
    hP.isHermitian hx2).le⟩
/-- Counterexample refuting `alpha2Paper` and `lyapMaxEig` denominators on `C_{ε,1}`. -/
theorem lem_V_flows_alpha2_counterexample :
    let P := mat2 1 0 0 1; let x_ε := liftToErrorState (mkTwoAgentState 1 0 1 2 0 0 0 5 0)
    P.PosDef ∧ x_ε ∈ twoAgentErrorFlowSet1 1 2 ∧ IsErrorConsistent x_ε ∧ (gammaPaper P 1 2 1 /
      alpha2Paper 1 2 P) * lyapFun 1 2 P x_ε < ⟪∇ (lyapFun 1 2 P) x_ε, twoAgentErrorFlowMap x_ε⟫_ℝ
      ∧ (gammaPaper P 1 2 1 / lyapMaxEig P 12) * lyapFun 1 2 P x_ε < ⟪∇ (lyapFun 1 2 P) x_ε,
      twoAgentErrorFlowMap x_ε⟫_ℝ := by
  classical
  dsimp only; set P := mat2 1 0 0 1; set x_ε := liftToErrorState (mkTwoAgentState 1 0 1 2 0 0 0 5 0)
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hP : P.PosDef := (posDef_mat2_iff 1 0 1).mpr ⟨by norm_num, by norm_num⟩
  have hx : x_ε ∈ twoAgentErrorFlowSet1 1 2 := ⟨⟨⟨by simp [x_ε], by simp [x_ε]⟩, by simp [x_ε],
    by simp [x_ε]⟩, by simp [x_ε], ⟨by simp [x_ε], by simp [x_ε]⟩⟩
  have hV : lyapFun 1 2 P x_ε = 2 := by
    rw [lyapFun_def, lyapQuad_eq hP.isHermitian, rFun_def, hFun_def]; simp [P, x_ε]; norm_num
  have hgrad : ⟪∇ (lyapFun 1 2 P) x_ε, twoAgentErrorFlowMap x_ε⟫_ℝ = 2 := by
    rw [inner_gradient_lyapFun_eq 1 2 hP.isHermitian x_ε, rFun_def, hFun_def]
    simp [P, x_ε]; norm_num
  have hgamma : gammaPaper P 1 2 1 = 25 := (by rw [gammaPaper_def]; simp [P]; norm_num)
  have he₁_norm : ‖e₁‖ = 1 := (by simp [e₁])
  have hmax12 : 145 ≤ lyapMaxEig P 12 := by
    have hle := lyapQuad_le_lyapMaxEig_mul_norm_sq P (Tmax := 12) (r := 12) ⟨by norm_num, le_rfl⟩ e₁
    have hq : lyapQuad P 12 e₁ = 145 := by rw [lyapQuad_eq hP.isHermitian]; simp [P, e₁]; norm_num
    rwa [hq, he₁_norm, one_pow, mul_one] at hle
  have halpha2 : 122 ≤ alpha2Paper 1 2 P := by
    rw [alpha2Paper_def]; simp only [hP.isHermitian, ↓reduceDIte]
    refine le_trans ?_ (Finset.le_sup' _ (show ((1 : ℝ), (0 : ℝ)) ∈
      (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ)) by simp))
    dsimp only; set r11 : ℝ := 1 * hFun 1 2 1 + 2 * (5 - 0)
    have hray :=
      (lyapMat_isHermitian hP.isHermitian r11).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
        e₁
    have hdot : ⟪e₁, (lyapMat P r11).toEuclideanLin e₁⟫_ℝ = 122 := by
      trans lyapQuad P r11 e₁
      · rw [lyapQuad_def]; simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct, Fin.sum_univ_two, mul_comm]
      · rw [show r11 = 11 by dsimp [r11]; rw [hFun_def]; norm_num, lyapQuad_eq hP.isHermitian]
        simp [P, e₁]; norm_num
    change 122 ≤ (lyapMat_isHermitian hP.isHermitian r11).eigenvalues₀ ⟨0, Fintype.card_pos⟩
    rwa [hdot, he₁_norm, one_pow, mul_one] at hray
  refine ⟨hP, hx, isErrorConsistent_liftToErrorState _, ?_, ?_⟩ <;>
    (rw [hgamma, hV, hgrad, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith)
end FlowDerivative

/-! ### 3. Discrete-Time Jump Analysis and Error-Consistency Counterexample -/
section JumpDecrease
private lemma inner_toEuclideanLin_eq_dot (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin
    2)) : ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two, mul_comm]
private lemma le_sigmaMax_of_forall {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP :
    P.IsHermitian) {b : ℝ} (hb : ∀ v : EuclideanSpace ℝ (Fin 2), b * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ ((-jumpLMI
    c d μ T P) *ᵥ v.ofLp)) : b ≤ sigmaMax c d μ T P hP := by
  rw [sigmaMax_def]; set hA := neg_jumpLMI_isHermitian c d μ T hP
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set eBasis := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2))
  set u : EuclideanSpace ℝ (Fin 2) := eBasis ⟨1, by decide⟩
  have hu_norm : ‖u‖ = 1 := eBasis.orthonormal.1 ⟨1, by decide⟩
  have heig : (-jumpLMI c d μ T P).toEuclideanLin u = hA.eigenvalues₀ ⟨1, by decide⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨1, by decide⟩
  have h1 := hb u; rw [← inner_toEuclideanLin_eq_dot, heig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu_norm] at h1; linarith
/-- Exact preservation of `lyapFun c d P` along jumps `ℓ.1 < 5` on `initSet c d`. -/
theorem lyapFun_jump_eq_of_lt_five {c d : ℝ} (hc : 0 < c) (μ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) {ℓ
    : Fin 6} (hℓ : ℓ.1 < 5) {x_ε : TwoAgentErrorSpace} (hx : x_ε ∈ initSet c d ∩
    twoAgentErrorJumpSetPiece d ℓ) : lyapFun c d P (twoAgentErrorJumpMapPiece c d μ ℓ x_ε) -
    lyapFun c d P x_ε = 0 := by
  obtain ⟨hM, _, hτ0, hp⟩ := hx; have hpiece := mem_initSetPiece_of_mem_initSet hM hp
  rw [lyapFun_def, lyapFun_def, errVec_twoAgentErrorJumpMapPiece_of_lt_five c d μ x_ε hℓ,
    sub_eq_zero]; congr 1; fin_cases ℓ <;>
    [ (simp [rFun_def, hFun_def, hτ0, hpiece.2.1]; ring);
      (simp [rFun_def, hFun_def, hτ0, hpiece.2.1]; field_simp [hc.ne']; ring);
      (simp [rFun_def, hFun_def, hτ0, hpiece.2.1]; ring);
      (simp [rFun_def, hFun_def, hτ0, hpiece.2.1]; field_simp [hc.ne']; ring);
      (simp [rFun_def, hFun_def, hτ0, hpiece.2.1]; ring); simp at hℓ ]
/-- Jump difference identity at stage `ℓ = 5` on error-consistent `initSet c d ∩ D_{ε,6}`. -/
theorem lyapFun_jump6_sub_eq {c d : ℝ} (hc : 0 < c) (μ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) {x_ε :
    TwoAgentErrorSpace} (hx : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons :
    IsErrorConsistent x_ε) : lyapFun c d P (twoAgentErrorJumpMapPiece c d μ 5 x_ε) - lyapFun c d P
    x_ε = (errVec x_ε).ofLp ⬝ᵥ (jumpLMI c d μ (6 * d) P *ᵥ (errVec x_ε).ofLp) := by
  have hr_post : rFun c d (timerCoord (baseState (twoAgentErrorJumpMapPiece c d μ 5 x_ε))) (pCoord
    (baseState (twoAgentErrorJumpMapPiece c d μ 5 x_ε))) (qCoord (baseState
    (twoAgentErrorJumpMapPiece c d μ 5 x_ε))) = 6 * d := by
    simp [rFun_def, hFun_def]; field_simp [hc.ne']; ring
  have hr_pre : rFun c d (timerCoord (baseState x_ε)) (pCoord (baseState x_ε)) (qCoord (baseState
    x_ε)) = 0 := by
    rw [rFun_def, hx.2.2.1, show pCoord (baseState x_ε) = 5 by simpa using hx.2.2.2]; ring
  have hmat0 : lyapMat P 0 = P := by
    rw [lyapMat_def, zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [lyapFun_def, lyapFun_def, errVec_jump6_eq_jumpGainMat μ hx hcons, hr_post, hr_pre,
    lyapQuad_def, lyapQuad_def, hmat0, jumpLMI_def, Matrix.sub_mulVec, dotProduct_sub]; congr 1
  symm; rw [WithLp.ofLp_toLp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
/-- Strict quadratic jump decrease at `ℓ = 5` on error-consistent `initSet c d ∩ D_{ε,6}`. -/
theorem lyapFun_jump6_sub_le {c d μ σ : ℝ} (hc : 0 < c) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP :
    P.PosDef) (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) {x_ε :
    TwoAgentErrorSpace} (hx : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons :
    IsErrorConsistent x_ε) : lyapFun c d P (twoAgentErrorJumpMapPiece c d μ 5 x_ε) - lyapFun c d P
    x_ε ≤ -σ * ‖errVec x_ε‖ ^ 2 := lyapFun_jump6_sub_eq hc μ P hx hcons ▸ jumpLMI_quad_le
    hP.isHermitian hσ (errVec x_ε)
/-- Contraction `V(G_6(x_ε)) ≤ (1 - σ / lyapMaxEig P (6 * d)) * V(x_ε)` at stage `ℓ = 5`. -/
theorem lyapFun_jump6_le_mul {c d μ σ : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P : Matrix (Fin 2) (Fin 2)
    ℝ} (hP : P.PosDef) (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) {x_ε :
    TwoAgentErrorSpace} (hx : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons :
    IsErrorConsistent x_ε) : lyapFun c d P (twoAgentErrorJumpMapPiece c d μ 5 x_ε) ≤ (1 - σ /
    lyapMaxEig P (6 * d)) * lyapFun c d P x_ε := by
  have hsub := lyapFun_jump6_sub_le hc hP hσ hx hcons
  have hT_nn : 0 ≤ 6 * d := by linarith [hc.le.trans hcd]
  have hmax_pos := (lyapMinEig_pos hP hT_nn).trans_le (lyapMinEig_le_lyapMaxEig P hT_nn)
  have hupper := lyapFun_le_lyapMaxEig_mul_infDist_sq hc hcd P (Or.inr (Set.mem_iUnion.mpr ⟨5,
    hx.2⟩))
  rw [infDist_syncSet_eq_norm (hc.le.trans hcd) hx.2.1] at hupper
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hmax_pos).mpr (by linarith) : lyapFun c d P
    x_ε / lyapMaxEig P (6 * d) ≤ ‖errVec x_ε‖ ^ 2) hσ.1.le
  linarith [show (1 - σ / lyapMaxEig P (6 * d)) * lyapFun c d P x_ε =
    lyapFun c d P x_ε - σ * (lyapFun c d P x_ε / lyapMaxEig P (6 * d)) by ring]
/-- Counterexample showing `IsErrorConsistent` is required on `TwoAgentErrorSpace` at `ℓ = 5`. -/
theorem lem_V_jumps_inconsistent_counterexample :
    let P := mat2 1 0 0 30; let mi : Fin 6 → ℝ := ![-1, -2, -3, -4, -5, 0]
    let x_ε := mkErrorState (EuclideanSpace.single 0 1) (mkTwoAgentState 0 0 1 1 0 mi 0 5 1)
    let σ : ℝ := 1 / 2
    ∃ hP : P.PosDef, (-jumpLMI 1 1 (1 / 4) 6 P).PosDef ∧ σ ∈ Set.Ioc 0 (sigmaMax 1 1 (1 / 4) 6 P
      hP.isHermitian) ∧ x_ε ∈ initSet 1 1 ∩ twoAgentErrorJumpSetPiece 1 5 ∧ ¬ IsErrorConsistent x_ε
      ∧ lyapFun 1 1 P (twoAgentErrorJumpMapPiece 1 1 (1 / 4) 5 x_ε) - lyapFun 1 1 P x_ε = 0 ∧ -σ *
      ‖errVec x_ε‖ ^ 2 < lyapFun 1 1 P (twoAgentErrorJumpMapPiece 1 1 (1 / 4) 5 x_ε) - lyapFun 1 1
      P x_ε := by
  dsimp only; set P := mat2 1 0 0 30; set mi : Fin 6 → ℝ := ![-1, -2, -3, -4, -5, 0]
  set x_ε := mkErrorState (EuclideanSpace.single 0 1) (mkTwoAgentState 0 0 1 1 0 mi 0 5 1)
  have hLMI : IsJumpLyapunovMatrix 1 1 (1 / 4) 6 P := isJumpLyapunovMatrix_mat2 (by norm_num)
    (by norm_num) (by rw [gamma1_def, gamma2_def]; norm_num)
  have hneg_eq : -jumpLMI 1 1 (1 / 4) 6 P = mat2 1 0 0 (71 / 4) := by
    rw [jumpLMI_def, lyapMat_def, exp_smul_driftMat, jumpGainMat_def, gamma1_def, gamma2_def,
      mat2_transpose, mat2_transpose, mat2_mul, mat2_mul, mat2_mul, mat2_mul, mat2_sub, mat2_neg]
    congr 1 <;> norm_num
  have hσ_le : (1 : ℝ) ≤ sigmaMax 1 1 (1 / 4) 6 P hLMI.1.isHermitian := by
    refine le_sigmaMax_of_forall hLMI.1.isHermitian fun v ↦ ?_; rw [hneg_eq, norm_sq_fin2]
    have hdot : v.ofLp ⬝ᵥ (mat2 1 0 0 (71 / 4) *ᵥ v.ofLp) = (v 0) ^ 2 + (71 / 4) * (v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one,
        mat2_one_zero, mat2_one_one]; change v 0 * _ + v 1 * _ = _; ring
    rw [hdot]; nlinarith [sq_nonneg (v 1)]
  have hxS : x_ε ∈ twoAgentErrorStateSet 1 :=
    ⟨⟨by simp [x_ε], by simp [x_ε]⟩, by simp [x_ε], by simp [x_ε]⟩
  have hxM : x_ε ∈ initSet 1 1 := Set.mem_iUnion.mpr ⟨5, mem_initSetPiece_five_iff.mpr
    ⟨hxS, by simp [x_ε], by simp [x_ε], by simp [x_ε, mi, rhoI_def],
      by simp [x_ε, mi, rhoI_def]; norm_num, by simp [x_ε, mi, rhoK_def]; norm_num,
      by simp [x_ε, mi, rhoK_def]; norm_num, by simp [x_ε, mi, rhoI_def]; norm_num⟩⟩
  have herr_eq : errVec (twoAgentErrorJumpMapPiece 1 1 (1 / 4) 5 x_ε) = errVec x_ε := by
    rw [errVec_twoAgentErrorJumpMapPiece_five, show offsetFeedback (memICoord (baseState x_ε)) = 0
      by
        rw [offsetFeedback_def]; simp [x_ε, mi]; norm_num,
      show rateFeedback (1 / 4) (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε)) = 0 by
        rw [rateFeedback_def]; simp [x_ε, mi]; norm_num]
    ext i; fin_cases i <;> simp
  have hdiff : lyapFun 1 1 P (twoAgentErrorJumpMapPiece 1 1 (1 / 4) 5 x_ε) - lyapFun 1 1 P x_ε = 0
    := by
    rw [lyapFun_def, lyapFun_def, herr_eq, lyapQuad_eq hLMI.1.isHermitian, lyapQuad_eq
      hLMI.1.isHermitian]; simp [x_ε, P]
  exact ⟨hLMI.1, hLMI.2, ⟨by norm_num, by linarith⟩, ⟨hxM, hxS, by simp [x_ε], by simp [x_ε]⟩,
    by simp [x_ε], hdiff, by rw [hdiff, show ‖errVec x_ε‖ ^ 2 = 1 by simp [x_ε]]; norm_num⟩
end JumpDecrease

/-! ### 4. Quantitative Trajectory Bound, Global Attractivity, and Clock Synchronization -/
section MainConvergenceTheorem
/-- Per-cycle jump contraction factor `η = |1 - σ / lyapMaxEig P (6 * d)|`. -/
noncomputable def etaRate (P : Matrix (Fin 2) (Fin 2) ℝ) (d σ : ℝ) : ℝ :=
  |1 - σ / lyapMaxEig P (6 * d)|
theorem etaRate_def (P : Matrix (Fin 2) (Fin 2) ℝ) (d σ : ℝ) : etaRate P d σ = |1 - σ / lyapMaxEig
    P (6 * d)| := rfl
/-- Average per-step flow factor `ρ = exp (gammaPaper P c d epsParam * c / (2 * lyapMinEig))`. -/
noncomputable def rhoRate (P : Matrix (Fin 2) (Fin 2) ℝ) (c d epsParam : ℝ) : ℝ := Real.exp
    (gammaPaper P c d epsParam * c / (2 * lyapMinEig P (6 * d)))
theorem rhoRate_def (P : Matrix (Fin 2) (Fin 2) ℝ) (c d epsParam : ℝ) : rhoRate P c d epsParam =
    Real.exp (gammaPaper P c d epsParam * c / (2 * lyapMinEig P (6 * d))) := rfl
private lemma one_le_rhoRate {c d epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P : Matrix (Fin 2) (Fin
    2) ℝ} (hP : P.PosDef) (heps : 0 < epsParam) : 1 ≤ rhoRate P c d epsParam := by
  rw [rhoRate_def, Real.one_le_exp_iff]; exact div_nonneg (mul_nonneg (gammaPaper_nonneg hP c d
    heps) hc.le) (mul_nonneg zero_le_two (lyapMinEig_pos hP (by linarith [hc.le.trans hcd])).le)
/-- Any feasible `IsJumpLyapunovMatrix c d μ T P` certificate (`0 < c ≤ d`) forces `0 < μ`. -/
theorem mu_pos_of_isJumpLyapunovMatrix {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 < c)
    (hcd : c ≤ d) (hLMI : IsJumpLyapunovMatrix c d μ T P) : 0 < μ := by
  have habs := abs_lt.mp (abs_one_sub_mul_gamma2_lt_one_of_isJumpLyapunovMatrix hLMI)
  exact pos_of_mul_pos_left (by linarith : 0 < μ * gamma2 c d) (by rw [gamma2_def]; linarith)
private lemma twoAgentErrorTraj_mem_flowSet {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {ξ :
    TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) {t : ℝ} {j :
    ℕ} (ht : (t, j) ∈ Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ)) : twoAgentErrorTraj c
    d μ ξ (t, j) ∈ twoAgentErrorFlowSet c d := by
  rw [twoAgentErrorTraj_def]; dsimp only
  have hs : t - twoAgentErrorSched c d μ ξ j ∈ Set.Icc 0 (timerCoord (baseState (twoAgentErrorSeq c
    d μ ξ j))) :=
    ⟨sub_nonneg.mpr ht.1, by have h2 := ht.2; rw [twoAgentErrorSched_succ] at h2; linarith⟩
  rcases twoAgentErrorSeq_mem_flowSet hc hcd μ hξ j with
    ⟨⟨hτd, hp, hq⟩, hq0, hτc⟩ | ⟨⟨hτd, hp, hq⟩, hq1, _⟩
  · exact Or.inl ⟨⟨⟨by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩,
      by simpa using hp, by simpa using hq⟩, by simpa using hq0,
      by simp; linarith [hs.2], by simp; linarith [hs.1, hτc.2]⟩
  · exact Or.inr ⟨⟨⟨by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩,
      by simpa using hp, by simpa using hq⟩, by simpa using hq1,
      by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩
private lemma errVec_flowStep_of_eq_zero {z : TwoAgentErrorSpace} (h1 : errVec z 1 = 0) (s : ℝ) :
    errVec (twoAgentErrorFlowStep z s) = errVec z := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [h1]
private lemma timerCoord_jumpMapPiece_same (c μ : ℝ) (ℓ : Fin 6) (y : TwoAgentErrorSpace) :
    timerCoord (baseState (twoAgentErrorJumpMapPiece c c μ ℓ y)) = c := by fin_cases ℓ <;> simp
private lemma pCoord_jumpMapPiece_lt_five (c d μ : ℝ) {ℓ : Fin 6} (hℓ : ℓ.1 < 5) (y :
    TwoAgentErrorSpace) (hp : pCoord (baseState y) = (ℓ.1 : ℝ)) : pCoord (baseState
    (twoAgentErrorJumpMapPiece c d μ ℓ y)) = (ℓ.1 : ℝ) + 1 := by
  fin_cases ℓ <;> [simp [hp]; simp [hp]; simp [hp]; simp [hp]; simp [hp]; simp at hℓ]
/-- Counterexample refuting the unfloored `η ^ (j / 6 : ℝ)` exponent at jump count `j = 5`. -/
theorem thm_unfloored_bound_counterexample :
    let c : ℝ := 1 / 100; let d : ℝ := 1 / 100; let μ : ℝ := 25
    let P := mat2 1 0 0 (1 + (7 / 200) ^ 2); let σ : ℝ := 99 / 100; let epsParam : ℝ := 1
    ∃ (hP : P.PosDef) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → TwoAgentErrorSpace), 0 < c ∧ c ≤ d ∧ 0 < μ
      ∧ (-jumpLMI c d μ (6 * d) P).PosDef ∧ σ ∈ Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)
      ∧ etaRate P d σ ^ (1 / 6 : ℝ) * rhoRate P c d epsParam < 1 ∧ IsMaximalSolution
      (twoAgentErrorHybridSystem c d μ) E_dom φ ∧ φ (0, 0) ∈ (twoAgentErrorFlowSet c d ∪
      twoAgentErrorJumpSet d) ∩ initSet c d ∧ IsErrorConsistent (φ (0, 0)) ∧ (6 * d, 5) ∈ E_dom ∧
      Real.sqrt ((lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) * etaRate P d σ ^ ((5 : ℝ) / 6) *
      rhoRate P c d epsParam ^ (5 : ℕ) * Real.exp (gammaPaper P c d epsParam * c / lyapMinEig P (6
      * d))) * Metric.infDist (φ (0, 0)) (syncSet d) < Metric.infDist (φ (6 * d, 5)) (syncSet d) :=
      by
  dsimp only; set P := mat2 1 0 0 (1 + (7 / 200) ^ 2); set σ : ℝ := 99 / 100
  let c0 : ℝ := 1 / 100; have hc : 0 < c0 := (by norm_num [c0]); have hcd : c0 ≤ c0 := le_rfl
  have hLMI : IsJumpLyapunovMatrix c0 c0 25 (6 * c0) P := isJumpLyapunovMatrix_mat2 (by norm_num)
    (by norm_num) (by rw [gamma1_def, gamma2_def]; norm_num [c0])
  have hneg_eq : -jumpLMI c0 c0 25 (6 * c0) P = mat2 1 0 0 1 := by
    rw [jumpLMI_def, lyapMat_def, exp_smul_driftMat, jumpGainMat_def, gamma1_def, gamma2_def,
      mat2_transpose, mat2_transpose, mat2_mul, mat2_mul, mat2_mul, mat2_mul, mat2_sub, mat2_neg]
    congr 1 <;> norm_num [c0]
  have hσ_mem : σ ∈ Set.Ioc 0 (sigmaMax c0 c0 25 (6 * c0) P hLMI.1.isHermitian) := by
    refine ⟨by norm_num [σ], le_trans (by norm_num [σ] : σ ≤ 1)
      (le_sigmaMax_of_forall hLMI.1.isHermitian fun v ↦ ?_)⟩
    rw [hneg_eq, norm_sq_fin2]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    change _ ≤ v 0 * _ + v 1 * _; linarith
  have hmin_ge : (9 / 10 : ℝ) ≤ lyapMinEig P (6 * c0) := le_lyapMinEig_of_forall (by norm_num [c0])
    fun r hr v ↦ by
      rw [lyapQuad_eq hLMI.1.isHermitian, norm_sq_fin2]
      simp only [P, mat2_zero_zero, mat2_zero_one, mat2_one_one]
      have hr2 : r ≤ 3 / 50 := by dsimp [c0] at hr; linarith [hr.2]
      have hcross : -(3 / 50) * ((v 0) ^ 2 + (v 1) ^ 2) ≤ 2 * r * v 0 * v 1 := by
        nlinarith [mul_nonneg hr.1 (sq_nonneg (v 0 + v 1)), hr2, sq_nonneg (v 0), sq_nonneg (v 1)]
      nlinarith [sq_nonneg (v 1 * r), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmax_le : lyapMaxEig P (6 * c0) ≤ 11 / 10 := lyapMaxEig_le_of_forall (by norm_num [c0]) fun
    r hr v ↦ by
      rw [lyapQuad_eq hLMI.1.isHermitian, norm_sq_fin2]
      simp only [P, mat2_zero_zero, mat2_zero_one, mat2_one_one]
      have hr2 : r ≤ 3 / 50 := by dsimp [c0] at hr; linarith [hr.2]
      have hrsq : r ^ 2 ≤ 9 / 2500 := by nlinarith [hr.1, hr2]
      have hcross : 2 * r * v 0 * v 1 ≤ (3 / 50) * ((v 0) ^ 2 + (v 1) ^ 2) := by
        nlinarith [mul_nonneg hr.1 (sq_nonneg (v 0 - v 1)), hr2, sq_nonneg (v 0), sq_nonneg (v 1)]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hgamma0 : gammaPaper P c0 c0 1 = 0 := (by rw [gammaPaper_def]; simp)
  have hrho1 : rhoRate P c0 c0 1 = 1 := (by rw [rhoRate_def, hgamma0]; simp)
  have heta_Ioo := one_sub_div_lyapMaxEig_mem_Ioo hLMI (by norm_num [c0]) hσ_mem
  have heta_pos : 0 < etaRate P c0 σ := by rw [etaRate_def, abs_of_pos heta_Ioo.1]; exact heta_Ioo.1
  have hmin_pos : 0 < lyapMinEig P (6 * c0) := lyapMinEig_pos hLMI.1 (by norm_num [c0])
  have heta_le : etaRate P c0 σ ≤ 1 / 10 := by
    rw [etaRate_def, abs_of_pos heta_Ioo.1]
    have hmax_pos := hmin_pos.trans_le (lyapMinEig_le_lyapMaxEig P (by norm_num [c0]))
    have hdiv : (9 / 10 : ℝ) ≤ σ / lyapMaxEig P (6 * c0) := (le_div_iff₀ hmax_pos).mpr
      (by dsimp [σ]; linarith)
    linarith
  have hrate_lt : etaRate P c0 σ ^ (1 / 6 : ℝ) * rhoRate P c0 c0 1 < 1 := by
    rw [hrho1, mul_one]; exact (Real.rpow_lt_rpow heta_pos.le (heta_le.trans_lt (by norm_num))
      (by norm_num : (0 : ℝ) < 1 / 6)).trans_eq (Real.one_rpow _)
  set x₀ := mkTwoAgentState 1 0 1 1 c0 0 0 0 0; set ξ := liftToErrorState x₀
  have hξ_C : ξ ∈ twoAgentErrorFlowSet c0 c0 :=
    Or.inl ⟨⟨⟨hc.le, le_rfl⟩, by simp [ξ, x₀], by simp [ξ, x₀]⟩, by simp [ξ, x₀], ⟨hc.le, le_rfl⟩⟩
  have hξ_M : ξ ∈ initSet c0 c0 := Set.mem_iUnion.mpr ⟨0,
    ⟨⟨hc.le, le_rfl⟩, by simp [ξ, x₀], by simp [ξ, x₀]⟩, by simp [ξ, x₀], by simp [ξ, x₀]⟩
  have hξ_e1 : errVec ξ 1 = 0 := (by simp [ξ, x₀])
  have hξ_norm : ‖errVec ξ‖ = 1 := by
    have hsq : ‖errVec ξ‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [ξ, x₀]
    nlinarith [norm_nonneg (errVec ξ)]
  have hseq5 : ∀ k ≤ 5, errVec (twoAgentErrorSeq c0 c0 25 ξ k) = errVec ξ ∧ timerCoord (baseState
    (twoAgentErrorSeq c0 c0 25 ξ k)) = c0 ∧ pCoord (baseState (twoAgentErrorSeq c0 c0 25 ξ k)) = (k
    : ℝ) := fun k hk ↦ by
    induction k with
    | zero => simp [ξ, x₀]
    | succ m ih =>
      obtain ⟨herr_m, _, hp_m⟩ := ih (by omega); let ℓm : Fin 6 := ⟨m, by omega⟩
      have hy_p : pCoord (baseState (twoAgentErrorFlowStep (twoAgentErrorSeq c0 c0 25 ξ m)
        (timerCoord (baseState (twoAgentErrorSeq c0 c0 25 ξ m))))) = (ℓm.1 : ℝ) := by
        simpa [ℓm] using hp_m
      refine ⟨?_, ?_, ?_⟩ <;> rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq _ _ _
        hy_p]
      · rw [errVec_twoAgentErrorJumpMapPiece_of_lt_five _ _ _ _ (by dsimp [ℓm]; omega),
          errVec_flowStep_of_eq_zero (by rw [herr_m]; exact hξ_e1), herr_m]
      · exact timerCoord_jumpMapPiece_same _ _ ℓm _
      · rw [pCoord_jumpMapPiece_lt_five _ _ _ (by dsimp [ℓm]; omega) _ hy_p]
        dsimp [ℓm]; push_cast; ring
  have hmem65 : (6 * c0, 5) ∈ Dynamics.eventTimeDomain (twoAgentErrorSched c0 c0 25 ξ) := by
    rw [Dynamics.mem_eventTimeDomain_iff]
    have hs : twoAgentErrorSched c0 c0 25 ξ 5 = 5 * c0 ∧
        twoAgentErrorSched c0 c0 25 ξ 6 = 6 * c0 := by
      constructor <;> simp only [twoAgentErrorSched_succ, twoAgentErrorSched_zero,
        (hseq5 0 (by omega)).2.1, (hseq5 1 (by omega)).2.1, (hseq5 2 (by omega)).2.1,
        (hseq5 3 (by omega)).2.1, (hseq5 4 (by omega)).2.1, (hseq5 5 (by omega)).2.1] <;> ring
    rw [hs.1, hs.2]; exact ⟨by norm_num [c0], le_rfl⟩
  have hdist0 : Metric.infDist (twoAgentErrorTraj c0 c0 25 ξ (0, 0)) (syncSet c0) = 1 := by
    rw [twoAgentErrorTraj_zero, infDist_syncSet_eq_norm hc.le (twoAgentErrorFlowSet_subset_stateSet
      _ _ hξ_C), hξ_norm]
  have hdist5 : Metric.infDist (twoAgentErrorTraj c0 c0 25 ξ (6 * c0, 5)) (syncSet c0) = 1 := by
    have hφ5_S := twoAgentErrorFlowSet_subset_stateSet _ _ (twoAgentErrorTraj_mem_flowSet hc.le hcd
      25 (Or.inl hξ_C) hmem65)
    have herr5 := (hseq5 5 le_rfl).1
    rw [infDist_syncSet_eq_norm hc.le hφ5_S, twoAgentErrorTraj_def]; dsimp only
    rw [errVec_flowStep_of_eq_zero (by rw [herr5]; exact hξ_e1), herr5, hξ_norm]
  refine ⟨hLMI.1, Dynamics.eventTimeDomain (twoAgentErrorSched c0 c0 25 ξ),
    twoAgentErrorTraj c0 c0 25 ξ, hc, hcd, by norm_num, hLMI.2, hσ_mem, hrate_lt,
    isMaximalSolution_twoAgentErrorTraj hc hcd 25 (Or.inl hξ_C),
    ⟨by rw [twoAgentErrorTraj_zero]; exact Or.inl hξ_C,
      by rw [twoAgentErrorTraj_zero]; exact hξ_M⟩,
    by rw [twoAgentErrorTraj_zero]; exact isErrorConsistent_liftToErrorState x₀, hmem65, ?_⟩
  rw [hdist0, hdist5, mul_one, hrho1, one_pow, mul_one, hgamma0, zero_mul, zero_div, Real.exp_zero,
    mul_one]
  set inside := (lyapMaxEig P (6 * c0) / lyapMinEig P (6 * c0)) * etaRate P c0 σ ^ ((5 : ℝ) / 6)
  have hinside_nn : 0 ≤ inside := mul_nonneg (div_nonneg (hmin_pos.le.trans
    (lyapMinEig_le_lyapMaxEig P (by norm_num [c0]))) hmin_pos.le) (Real.rpow_nonneg heta_pos.le _)
  have hinside_le : inside ≤ (11 / 9 : ℝ) * (1 / 10 : ℝ) ^ ((5 : ℝ) / 6) := mul_le_mul
    ((div_le_iff₀ hmin_pos).mpr (by linarith)) (Real.rpow_le_rpow heta_pos.le heta_le
    (by norm_num)) (Real.rpow_nonneg heta_pos.le _) (by norm_num)
  have hpow6_lt : ((11 / 9 : ℝ) * (1 / 10 : ℝ) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) < 1 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 10),
      show ((5 : ℝ) / 6) * (6 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  refine (Real.sqrt_lt_sqrt hinside_nn (hinside_le.trans_lt ?_)).trans_eq Real.sqrt_one
  by_contra! hge; linarith [show (1 : ℝ) ≤ ((11 / 9 : ℝ) * (1 / 10 : ℝ) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ)
    by simpa using pow_le_pow_left₀ zero_le_one hge 6]
private def countEven (a : ℕ) : ℕ → ℕ
  | 0 => 0 | j + 1 => countEven a j + if (a + j) % 2 = 0 then 1 else 0
private lemma countEven_eq (a m : ℕ) : countEven a m = (m + 1 - a % 2) / 2 := by
  induction m with
  | zero => dsimp [countEven]; omega
  | succ k ih => dsimp [countEven]; rw [ih]; split_ifs <;> omega
private def countFive (a : ℕ) : ℕ → ℕ
  | 0 => 0 | j + 1 => countFive a j + if (a + j) % 6 = 5 then 1 else 0
private lemma countFive_eq {a : ℕ} (ha : a < 6) (m : ℕ) : countFive a m = (a + m) / 6 := by
  induction m with
  | zero => dsimp [countFive]; omega
  | succ k ih => dsimp [countFive]; rw [ih]; split_ifs <;> omega
private lemma qCoord_of_mem_initSetPiece {c d : ℝ} {ℓ : Fin 6} {x_ε : TwoAgentErrorSpace} (hx : x_ε
    ∈ initSetPiece c d ℓ) : qCoord (baseState x_ε) = ((ℓ.1 % 2 : ℕ) : ℝ) := by
  fin_cases ℓ <;>
    [simpa using hx.2.2; simpa using hx.2.2.1; simpa using hx.2.2.1; simpa using hx.2.2.1; simpa
      using hx.2.2.1; simpa using hx.2.2.1]
private lemma seq_stage_and_cons {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ) {ξ :
    TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) {ℓ₀ : Fin 6}
    (hℓ₀ : ξ ∈ initSetPiece c d ℓ₀) (k : ℕ) : twoAgentErrorSeq c d μ ξ k ∈ initSetPiece c d ⟨(ℓ₀.1
    + k) % 6, Nat.mod_lt _ (by omega) ⟩ ∧ (IsErrorConsistent ξ → IsErrorConsistent
    (twoAgentErrorSeq c d μ ξ k)) := by
  have hp_k : pCoord (baseState (twoAgentErrorSeq c d μ ξ k)) = (((ℓ₀.1 + k) % 6 : ℕ) : ℝ) := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt ℓ₀.2] using pCoord_of_mem_initSetPiece hℓ₀
    | succ m ih =>
      let ℓm : Fin 6 := ⟨(ℓ₀.1 + m) % 6, Nat.mod_lt _ (by omega)⟩
      have hy_p : pCoord (baseState (twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ m) (timerCoord
        (baseState (twoAgentErrorSeq c d μ ξ m))))) = (ℓm.1 : ℝ) := by simpa [ℓm] using ih
      rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq c d μ hy_p]
      by_cases h5 : ℓm.1 < 5
      · rw [pCoord_jumpMapPiece_lt_five c d μ h5 _ hy_p]
        rw [show (ℓ₀.1 + (m + 1)) % 6 = ℓm.1 + 1 by dsimp [ℓm] at h5 ⊢; omega]; push_cast; ring
      · have hℓm5 : ℓm = 5 := Fin.ext (by dsimp [ℓm] at h5 ⊢; omega)
        have hv : (ℓ₀.1 + m) % 6 = 5 := congrArg Fin.val hℓm5
        rw [hℓm5, show (ℓ₀.1 + (m + 1)) % 6 = 0 by omega]; simp
  have hcomp := isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ
  have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  have hmem_k : (twoAgentErrorSched c d μ ξ k, k) ∈ Dynamics.eventTimeDomain (twoAgentErrorSched c
    d μ ξ) := ⟨le_rfl, hsched.monotone (Nat.le_succ k)⟩
  have htraj_k : twoAgentErrorTraj c d μ ξ (twoAgentErrorSched c d μ ξ k, k) = twoAgentErrorSeq c d
    μ ξ k := by rw [twoAgentErrorTraj_def]; dsimp only; rw [sub_self, twoAgentErrorFlowStep_zero]
  have hM_k : twoAgentErrorSeq c d μ ξ k ∈ initSet c d := htraj_k ▸ isForwardInvariant_initSet
    hc.le hcd μ hcomp.isSolution hsched.zero_mem_eventTimeDomain
    (by simpa using Set.mem_iUnion.mpr ⟨ℓ₀, hℓ₀⟩) hmem_k
  exact ⟨mem_initSetPiece_of_mem_initSet hM_k hp_k, fun hcons0 ↦ htraj_k ▸
    isForwardInvariant_isErrorConsistent c d μ hcomp.isSolution hsched.zero_mem_eventTimeDomain
    (by simpa using hcons0) hmem_k⟩
private lemma lyapFun_traj_slice_le {c d μ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P : Matrix
    (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (heps : 0 < epsParam) {ξ : TwoAgentErrorSpace} (hξ : ξ ∈
    twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) {ℓ₀ : Fin 6} (hℓ₀ : ξ ∈ initSetPiece c d ℓ₀)
    (j : ℕ) {t : ℝ} (ht : (t, j) ∈ Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ)) :
    let r_flow := gammaPaper P c d epsParam / lyapMinEig P (6 * d)
    lyapFun c d P (twoAgentErrorTraj c d μ ξ (t, j)) ≤ (if (ℓ₀.1 + j) % 2 = 0 then Real.exp (r_flow
      * c) else 1) * lyapFun c d P (twoAgentErrorSeq c d μ ξ j) := by
  dsimp only; set z := twoAgentErrorSeq c d μ ξ j; set σ_s := twoAgentErrorSched c d μ ξ
  have hq_z : qCoord (baseState z) = ((((ℓ₀.1 + j) % 6) % 2 : ℕ) : ℝ) := qCoord_of_mem_initSetPiece
    (seq_stage_and_cons hc hcd μ hξ hℓ₀ j).1
  rw [show ((ℓ₀.1 + j) % 6) % 2 = (ℓ₀.1 + j) % 2 by omega] at hq_z
  by_cases heven : (ℓ₀.1 + j) % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hq0 : qCoord (baseState z) = 0 := by simpa [heven] using hq_z
    have hz_C1 : z ∈ twoAgentErrorFlowSet1 c d := (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ
      j).resolve_right fun hC2 ↦ zero_ne_one (hq0.symm.trans hC2.2.1)
    have hcomp := isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ
    have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
    have ha : (σ_s j, j) ∈ Dynamics.eventTimeDomain σ_s := ⟨le_rfl, hsched.monotone (Nat.le_succ j)⟩
    set r_flow := gammaPaper P c d epsParam / lyapMinEig P (6 * d)
    have hslice := hcomp.isSolution.isHybridTimeDomain.slice_lyapunov_le_exp_mul (V := lyapFun c d
      P) (r_c := -r_flow) ha ht ht.1 ((continuous_lyapFun c d P).comp_continuousOn
      (hcomp.isSolution.isHybridArc.continuousOn_slice j)) fun _ s hs ↦ by
      obtain ⟨v, hv, hd⟩ := hcomp.isSolution.exists_hasDerivAt hs
      rw [twoAgentErrorHybridSystem_flowMap, Set.mem_singleton_iff] at hv; subst hv
      have hq_s : qCoord (baseState (twoAgentErrorTraj c d μ ξ (s, j))) = 0 := by
        rw [twoAgentErrorTraj_def, qCoord_twoAgentErrorFlowStep]; exact hq0
      have hs_C1 : twoAgentErrorTraj c d μ ξ (s, j) ∈ twoAgentErrorFlowSet1 c d :=
        (hcomp.isSolution.mem_flowSet hs).resolve_right fun hC2 ↦ zero_ne_one (hq_s.symm.trans
        hC2.2.1)
      have hgrad := hasGradientAt_lyapFun c d hP.isHermitian (twoAgentErrorTraj c d μ ξ (s, j))
      have hcomp_d := hgrad.hasFDerivAt.comp_hasDerivAt s hd
      rw [InnerProductSpace.toDual_apply_apply, ← hgrad.gradient] at hcomp_d
      exact ⟨_, hcomp_d, by
        simpa [neg_neg] using inner_gradient_lyapFun_le_of_mem_flowSet1 hc hcd hP heps hs_C1⟩
    rw [neg_neg, show twoAgentErrorTraj c d μ ξ (σ_s j, j) = z by
      rw [twoAgentErrorTraj_def]; dsimp only [z]; rw [sub_self, twoAgentErrorFlowStep_zero]]
      at hslice
    have ht_le_c : t - σ_s j ≤ c := by
      have h1 : t ≤ twoAgentErrorSched c d μ ξ (j + 1) := ht.2
      rw [twoAgentErrorSched_succ] at h1; dsimp only [σ_s, z] at *; linarith [hz_C1.2.2.2]
    have hr_nn : 0 ≤ r_flow := div_nonneg (gammaPaper_nonneg hP c d heps) (lyapMinEig_pos hP
      (by linarith [hc.le.trans hcd])).le
    exact hslice.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ht_le_c hr_nn)) (lyapFun_nonneg c d hP z))
  · simp only [heven, ↓reduceIte, one_mul]
    have hq1 : qCoord (baseState z) = 1 := by simpa [show (ℓ₀.1 + j) % 2 = 1 by omega] using hq_z
    change lyapFun c d P (twoAgentErrorFlowStep z (t - σ_s j)) ≤ lyapFun c d P z
    rw [lyapFun_def, lyapFun_def, lyapQuad_eq hP.isHermitian, lyapQuad_eq hP.isHermitian,
      errVec_twoAgentErrorFlowStep_zero, errVec_twoAgentErrorFlowStep_one,
      timerCoord_twoAgentErrorFlowStep, pCoord_twoAgentErrorFlowStep, qCoord_twoAgentErrorFlowStep,
      hq1, rFun_def, rFun_def, hFun_def]; exact le_of_eq (by ring)
private lemma lyapFun_traj_le_of_mem_initSet {c d μ σ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P :
    Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hLMI : (-jumpLMI c d μ (6 * d) P).PosDef) (hσ : σ ∈
    Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) (heps : 0 < epsParam) {ξ :
    TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) (hM0 : ξ ∈
    initSet c d) (hcons0 : IsErrorConsistent ξ) {t : ℝ} {j : ℕ} (ht : (t, j) ∈
    Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ)) : lyapFun c d P (twoAgentErrorTraj c d μ
    ξ (t, j)) ≤ etaRate P d σ ^ (j / 6 : ℕ) * rhoRate P c d epsParam ^ j * Real.exp (gammaPaper P c
    d epsParam * c / lyapMinEig P (6 * d)) * lyapFun c d P ξ := by
  obtain ⟨ℓ₀, hℓ₀⟩ := mem_initSet_iff.mp hM0
  set r_flow := gammaPaper P c d epsParam / lyapMinEig P (6 * d)
  have heta_Ioo := one_sub_div_lyapMaxEig_mem_Ioo ⟨hP, hLMI⟩ (by linarith [hc.trans_le hcd]) hσ
  have heta_eq : 1 - σ / lyapMaxEig P (6 * d) = etaRate P d σ := (abs_of_pos heta_Ioo.1).symm
  have heta_nn : 0 ≤ etaRate P d σ := heta_eq ▸ heta_Ioo.1.le
  have heta_le1 : etaRate P d σ ≤ 1 := heta_eq ▸ heta_Ioo.2.le
  have hcomp := isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ
  have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  have hseq_bound (k : ℕ) : lyapFun c d P (twoAgentErrorSeq c d μ ξ k) ≤ etaRate P d σ ^ countFive
    ℓ₀.1 k * Real.exp (r_flow * c) ^ countEven ℓ₀.1 k * lyapFun c d P ξ := by
    induction k with
    | zero => simp [countFive, countEven]
    | succ m ih =>
      set zm := twoAgentErrorSeq c d μ ξ m
      set ym := twoAgentErrorFlowStep zm (timerCoord (baseState zm))
      let ℓm : Fin 6 := ⟨(ℓ₀.1 + m) % 6, Nat.mod_lt _ (by omega)⟩
      have hmem_end : (twoAgentErrorSched c d μ ξ (m + 1), m) ∈ Dynamics.eventTimeDomain
        (twoAgentErrorSched c d μ ξ) := ⟨hsched.monotone (Nat.le_succ m), le_rfl⟩
      have htraj_end : twoAgentErrorTraj c d μ ξ (twoAgentErrorSched c d μ ξ (m + 1), m) = ym := by
        rw [twoAgentErrorTraj_def]; dsimp only [ym, zm]
        rw [twoAgentErrorSched_succ, add_sub_cancel_left]
      have hym_M : ym ∈ initSet c d := htraj_end ▸ isForwardInvariant_initSet hc.le hcd μ
        hcomp.isSolution hsched.zero_mem_eventTimeDomain (by simpa using hM0) hmem_end
      have hym_cons : IsErrorConsistent ym := htraj_end ▸ isForwardInvariant_isErrorConsistent c d
        μ hcomp.isSolution hsched.zero_mem_eventTimeDomain (by simpa using hcons0) hmem_end
      have hym_p : pCoord (baseState ym) = (ℓm.1 : ℝ) := by
        simpa [ym] using pCoord_of_mem_initSetPiece (seq_stage_and_cons hc hcd μ hξ hℓ₀ m).1
      have hym_D : ym ∈ twoAgentErrorJumpSetPiece d ℓm :=
        ⟨initSet_subset_stateSet c d hym_M, by simp [ym], hym_p⟩
      have hym_le : lyapFun c d P ym ≤ etaRate P d σ ^ countFive ℓ₀.1 m * Real.exp (r_flow * c) ^
        countEven ℓ₀.1 (m + 1) * lyapFun c d P ξ := by
        refine (htraj_end ▸ lyapFun_traj_slice_le hc hcd hP heps hξ hℓ₀ m hmem_end).trans
          ((mul_le_mul_of_nonneg_left ih (by split_ifs <;> positivity)).trans_eq ?_)
        dsimp [countEven]; split_ifs <;> simp [pow_add]; ring
      rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq c d μ hym_p]
      by_cases h5 : ℓm.1 < 5
      · rw [sub_eq_zero.mp (lyapFun_jump_eq_of_lt_five hc μ P h5 ⟨hym_M, hym_D⟩),
          show countFive ℓ₀.1 (m + 1) = countFive ℓ₀.1 m by
            dsimp [countFive]; simp [show (ℓ₀.1 + m) % 6 ≠ 5 by dsimp [ℓm] at h5; omega]]
        exact hym_le
      · have hℓm5 : ℓm = 5 := Fin.ext (by dsimp [ℓm] at h5 ⊢; omega)
        rw [hℓm5] at hym_D ⊢
        have hj6 := lyapFun_jump6_le_mul hc hcd hP hσ ⟨hym_M, hym_D⟩ hym_cons; rw [heta_eq] at hj6
        rw [show countFive ℓ₀.1 (m + 1) = countFive ℓ₀.1 m + 1 by
          dsimp [countFive]; simp [show (ℓ₀.1 + m) % 6 = 5 from congrArg Fin.val hℓm5], pow_succ]
        exact hj6.trans ((mul_le_mul_of_nonneg_left hym_le heta_nn).trans_eq (by ring))
  have hstep1 : lyapFun c d P (twoAgentErrorTraj c d μ ξ (t, j)) ≤ etaRate P d σ ^ countFive ℓ₀.1 j
    * Real.exp (r_flow * c) ^ countEven ℓ₀.1 (j + 1) * lyapFun c d P ξ := by
    refine (lyapFun_traj_slice_le hc hcd hP heps hξ hℓ₀ j ht).trans ((mul_le_mul_of_nonneg_left
      (hseq_bound j) (by split_ifs <;> positivity)).trans_eq ?_)
    dsimp [countEven]; split_ifs <;> simp [pow_add]; ring
  have heta_pow : etaRate P d σ ^ countFive ℓ₀.1 j ≤ etaRate P d σ ^ (j / 6) :=
    pow_le_pow_of_le_one heta_nn heta_le1 (by rw [countFive_eq ℓ₀.2]; omega)
  have hrho_ge1 := one_le_rhoRate hc hcd hP heps
  have hexp_eq_sq : Real.exp (r_flow * c) = rhoRate P c d epsParam ^ 2 := by
    rw [rhoRate_def, sq, ← Real.exp_add]; congr 1; dsimp [r_flow]; ring
  have hexp_pow : Real.exp (r_flow * c) ^ countEven ℓ₀.1 (j + 1) ≤ rhoRate P c d epsParam ^ j *
    Real.exp (r_flow * c) := by
    rw [hexp_eq_sq, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hrho_ge1 (by rw [countEven_eq]; omega)
  have hprod := mul_le_mul heta_pow hexp_pow (by positivity) (pow_nonneg heta_nn _)
  refine hstep1.trans ((mul_le_mul_of_nonneg_right hprod (lyapFun_nonneg c d hP ξ)).trans_eq ?_)
  rw [show r_flow * c = gammaPaper P c d epsParam * c / lyapMinEig P (6 * d) by
    dsimp [r_flow]; ring]; ring
/-- Sharp quantitative distance bound to `syncSet d` along consistent solutions on `initSet c d`. -/
theorem thm_twoAgent_bound_of_mem_initSet {c d μ σ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P :
    Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hLMI : (-jumpLMI c d μ (6 * d) P).PosDef) (hσ : σ ∈
    Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) (heps : 0 < epsParam) {E_dom : Set (ℝ ×
    ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace} (hsol : (twoAgentErrorHybridSystem c d μ).IsSolution E_dom
    φ) (hinit : φ (0, 0) ∈ (twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) ∩ initSet c d)
    (hcons : IsErrorConsistent (φ (0, 0))) {t : ℝ} {j : ℕ} (htj : (t, j) ∈ E_dom) : Metric.infDist
    (φ (t, j)) (syncSet d) ≤ Real.sqrt ((lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) * etaRate P d
    σ ^ (j / 6 : ℕ) * rhoRate P c d epsParam ^ j * Real.exp (gammaPaper P c d epsParam * c /
    lyapMinEig P (6 * d))) * Metric.infDist (φ (0, 0)) (syncSet d) := by
  obtain ⟨hsub, heq⟩ := eq_twoAgentErrorTraj_of_isSolution hc hcd μ hinit.1 hsol rfl
  have hV_le := heq (t, j) htj ▸ lyapFun_traj_le_of_mem_initSet hc hcd hP hLMI hσ heps hinit.1
    hinit.2 hcons (hsub htj)
  have hlow := lyapMinEig_mul_infDist_sq_le_lyapFun hc hcd P (Or.inl (heq (t, j) htj ▸
    twoAgentErrorTraj_mem_flowSet hc.le hcd μ hinit.1 (hsub htj)))
  have hhigh := lyapFun_le_lyapMaxEig_mul_infDist_sq hc hcd P hinit.1
  have hmin_pos : 0 < lyapMinEig P (6 * d) := lyapMinEig_pos hP (by linarith [hc.le.trans hcd])
  set K := (lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) * etaRate P d σ ^ (j / 6 : ℕ) * rhoRate P
    c d epsParam ^ j * Real.exp (gammaPaper P c d epsParam * c / lyapMinEig P (6 * d))
  have hK_nn : 0 ≤ K := by
    have hmax_nn := hmin_pos.le.trans (lyapMinEig_le_lyapMaxEig P (by linarith [hc.le.trans hcd]))
    have heta_nn : 0 ≤ etaRate P d σ := (by rw [etaRate_def]; exact abs_nonneg _)
    have hrho_nn : 0 ≤ rhoRate P c d epsParam := (by rw [rhoRate_def]; positivity)
    dsimp [K]; positivity
  have hsq_le : (Metric.infDist (φ (t, j)) (syncSet d)) ^ 2 ≤ K * (Metric.infDist (φ (0, 0))
    (syncSet d)) ^ 2 := by
    rw [← le_div_iff₀' hmin_pos] at hlow
    refine (hlow.trans ((div_le_div_of_nonneg_right hV_le hmin_pos.le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh
      (by rw [etaRate_def, rhoRate_def]; positivity)) hmin_pos.le))).trans_eq ?_
    dsimp [K]; field_simp [hmin_pos.ne']
  rw [← Real.sqrt_sq (Metric.infDist_nonneg (x := φ (t, j))), ← Real.sqrt_sq (Metric.infDist_nonneg
    (x := φ (0, 0))), ← Real.sqrt_mul hK_nn]
  exact Real.sqrt_le_sqrt hsq_le
/-- Completeness and convergence to `syncSet d` on `initSet c d` when `η ^ (1 / 6 : ℝ) * ρ < 1`. -/
theorem thm_twoAgent_tendsto_of_mem_initSet {c d μ σ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P :
    Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hLMI : (-jumpLMI c d μ (6 * d) P).PosDef) (hσ : σ ∈
    Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) (heps : 0 < epsParam) (hrate : etaRate P d
    σ ^ (1 / 6 : ℝ) * rhoRate P c d epsParam < 1) {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ →
    TwoAgentErrorSpace} (hmax : IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_dom φ) (hM0 :
    φ (0, 0) ∈ initSet c d) (hcons : IsErrorConsistent (φ (0, 0))) :
    Dynamics.IsCompleteHybridTimeDomain E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈
    E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) (syncSet d) < ε := by
  obtain ⟨hdom_eq, _, hcomp⟩ := isComplete_of_isMaximalSolution_twoAgentError hc hcd μ hmax
  refine ⟨hcomp, fun ε hε ↦ ?_⟩; set q := etaRate P d σ * rhoRate P c d epsParam ^ 6
  have heta_nn : 0 ≤ etaRate P d σ := by rw [etaRate_def]; exact abs_nonneg _
  have hrho_ge1 := one_le_rhoRate hc hcd hP heps
  have hq_nn : 0 ≤ q := mul_nonneg heta_nn (pow_nonneg (zero_le_one.trans hrho_ge1) 6)
  have hq_lt1 : q < 1 := by
    rw [show q = (etaRate P d σ ^ (1 / 6 : ℝ) * rhoRate P c d epsParam) ^ (6 : ℕ) by
      rw [mul_pow, ← Real.rpow_mul_natCast heta_nn, show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num,
        Real.rpow_one]]
    exact pow_lt_one₀ (mul_nonneg (Real.rpow_nonneg heta_nn _) (zero_le_one.trans hrho_ge1)) hrate
      (by decide)
  have hmin_pos : 0 < lyapMinEig P (6 * d) := lyapMinEig_pos hP (by linarith [hc.le.trans hcd])
  have hmax_pos := hmin_pos.trans_le (lyapMinEig_le_lyapMaxEig P (by linarith [hc.le.trans hcd]))
  set d1 := Metric.infDist (φ (0, 0)) (syncSet d) + 1
  have hd1_pos : 0 < d1 := by linarith [Metric.infDist_nonneg (x := φ (0, 0)) (s := syncSet d)]
  let E := Real.exp (gammaPaper P c d epsParam * c / lyapMinEig P (6 * d))
  have hE_pos : 0 < E := Real.exp_pos _
  set C1 := (lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) * rhoRate P c d epsParam ^ 5 * E
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn
    hq_lt1).eventually (Metric.ball_mem_nhds 0 (div_pos (sq_pos_of_pos (div_pos hε hd1_pos))
    hC1_pos)))
  have hsched_le (k : ℕ) : twoAgentErrorSched c d μ (φ (0, 0)) k ≤ (k : ℝ) * d := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hzm := (twoAgentErrorFlowSet_subset_stateSet c d (twoAgentErrorSeq_mem_flowSet hc.le hcd
        μ hmax.2.2.1 m)).1.2
      rw [twoAgentErrorSched_succ]; push_cast; linarith
  refine ⟨d + (d + 1) * (6 * (N : ℝ)), fun t j htj hT ↦ ?_⟩
  have ht_le : t ≤ ((j + 1 : ℕ) : ℝ) * d := (hdom_eq ▸ htj).2.trans (hsched_le (j + 1))
  have hj_nat : 6 * N ≤ j := by
    exact_mod_cast (show 6 * (N : ℝ) ≤ (j : ℝ) by
      have hd_pos : 0 < d := hc.trans_le hcd; push_cast at ht_le; nlinarith)
  have hq_le_N : q ^ (j / 6) ≤ q ^ N := pow_le_pow_of_le_one hq_nn hq_lt1.le (by omega)
  have hqN_lt : C1 * q ^ N < (ε / d1) ^ 2 := by
    have hm := hN N le_rfl; rw [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hq_nn N)] at hm
    have hm' := mul_lt_mul_of_pos_left hm hC1_pos; rwa [mul_div_cancel₀ _ hC1_pos.ne'] at hm'
  have hj_split : etaRate P d σ ^ (j / 6) * rhoRate P c d epsParam ^ j ≤ q ^ N * rhoRate P c d
    epsParam ^ 5 := by
    rw [show rhoRate P c d epsParam ^ j = (rhoRate P c d epsParam ^ 6) ^ (j / 6) * rhoRate P c d
      epsParam ^ (j % 6) by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod],
      show etaRate P d σ ^ (j / 6) * ((rhoRate P c d epsParam ^ 6) ^ (j / 6) * rhoRate P c d
        epsParam ^ (j % 6)) = q ^ (j / 6) * rhoRate P c d epsParam ^ (j % 6) by
        dsimp [q]; rw [mul_pow]; ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrho_ge1 (by omega)) (pow_nonneg hq_nn
      _)).trans (mul_le_mul_of_nonneg_right hq_le_N (pow_nonneg (zero_le_one.trans hrho_ge1) 5))
  set rad := (lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) * etaRate P d σ ^ (j / 6) * rhoRate P c
    d epsParam ^ j * E
  have hrad_nn : 0 ≤ rad := by
    have hrho_nn : 0 ≤ rhoRate P c d epsParam := zero_le_one.trans hrho_ge1; dsimp [rad]; positivity
  have hrad_le : rad ≤ C1 * q ^ N := (by dsimp [rad]; ring : rad = _).le.trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_split (div_nonneg hmax_pos.le
    hmin_pos.le)) hE_pos.le).trans_eq (by dsimp [C1]; ring))
  have hsqrt_lt : Real.sqrt rad < ε / d1 := (Real.sqrt_lt_sqrt hrad_nn (hrad_le.trans_lt
    hqN_lt)).trans_eq (Real.sqrt_sq (div_pos hε hd1_pos).le)
  refine (thm_twoAgent_bound_of_mem_initSet hc hcd hP hLMI hσ heps hmax.1 ⟨hmax.2.2.1, hM0⟩ hcons
    htj).trans_lt ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_nonneg rad)).trans_lt ?_)
  exact (mul_lt_mul_of_pos_right hsqrt_lt hd1_pos).trans_eq (div_mul_cancel₀ ε hd1_pos.ne')
/-- Global attractivity of `syncSet d` on consistent states from arbitrary memory buffers. -/
theorem thm_twoAgent_globallyAttractive {c d μ σ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P :
    Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hLMI : (-jumpLMI c d μ (6 * d) P).PosDef) (hσ : σ ∈
    Set.Ioc 0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) (heps : 0 < epsParam) (hrate : etaRate P d
    σ ^ (1 / 6 : ℝ) * rhoRate P c d epsParam < 1) : IsGloballyAttractiveOn
    (twoAgentErrorHybridSystem c d μ) (syncSet d) {x_ε ∈ twoAgentErrorFlowSet c d ∪
    twoAgentErrorJumpSet d | IsErrorConsistent x_ε} := by
  intro E_dom φ hmax hB
  obtain ⟨tstar, jstar, E_shift, ψ, _, htstar_mem, hmax_shift, hψ0_eq, hψ0_M, htail⟩ :=
    exists_shifted_maximalSolution_mem_initSet hc hcd μ hmax
  obtain ⟨_, hconv_ψ⟩ := thm_twoAgent_tendsto_of_mem_initSet hc hcd hP hLMI hσ heps hrate
    hmax_shift hψ0_M (hψ0_eq.symm ▸ isForwardInvariant_isErrorConsistent c d μ hmax.1 hmax.2.1 hB.2
    htstar_mem)
  refine ⟨(isComplete_of_isMaximalSolution_twoAgentError hc hcd μ hmax).2.2, fun ε hε ↦ ?_⟩
  obtain ⟨T_shift, hT_shift⟩ := hconv_ψ ε hε
  refine ⟨max (tstar + (jstar : ℝ)) (T_shift + tstar + (jstar : ℝ)), fun t j htj hge ↦ ?_⟩
  obtain ⟨_, hj_ge, hmem_shift, hφ_eq⟩ := htail htj ((le_max_left ..).trans hge)
  rw [hφ_eq]; refine hT_shift hmem_shift ?_; rw [Nat.cast_sub hj_ge]
  linarith [le_max_right (tstar + (jstar : ℝ)) (T_shift + tstar + (jstar : ℝ))]
/-- Completeness and asymptotic clock and rate synchronization for `twoAgentHybridSystem c d μ`. -/
theorem twoAgent_clock_and_rate_sync {c d μ σ epsParam : ℝ} (hc : 0 < c) (hcd : c ≤ d) {P : Matrix
    (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hLMI : (-jumpLMI c d μ (6 * d) P).PosDef) (hσ : σ ∈ Set.Ioc
    0 (sigmaMax c d μ (6 * d) P hP.isHermitian)) (heps : 0 < epsParam) (hrate : etaRate P d σ ^ (1
    / 6 : ℝ) * rhoRate P c d epsParam < 1) {E_dom : Set (ℝ × ℕ)} {ψ : ℝ × ℕ → TwoAgentSpace} (hmax
    : IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ) : Dynamics.IsCompleteHybridTimeDomain
    E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
    |tauICoord (ψ (t, j)) - tauKCoord (ψ (t, j))| < ε ∧
        |aICoord (ψ (t, j)) - aKCoord (ψ (t, j))| < ε := by
  have hmax_err := isMaximalSolution_liftToErrorState hmax
  obtain ⟨hcomp, hconv⟩ := thm_twoAgent_globallyAttractive hc hcd hP hLMI hσ heps hrate hmax_err
    ⟨hmax_err.2.2.1, isErrorConsistent_liftToErrorState (ψ (0, 0))⟩
  obtain ⟨hsub, heq⟩ := eq_twoAgentErrorTraj_of_isSolution hc hcd μ hmax_err.2.2.1 hmax_err.1 rfl
  refine ⟨hcomp, fun ε hε ↦ ?_⟩; obtain ⟨T, hT⟩ := hconv ε hε; refine ⟨T, fun t j htj hge ↦ ?_⟩
  have hdist_lt := hT htj hge
  have hS_tj : liftToErrorState (ψ (t, j)) ∈ twoAgentErrorStateSet d :=
    twoAgentErrorFlowSet_subset_stateSet c d (show (liftToErrorState ∘ ψ) (t, j) ∈ _ from
      heq (t, j) htj ▸ twoAgentErrorTraj_mem_flowSet hc.le hcd μ hmax_err.2.2.1 (hsub htj))
  rw [Function.comp_apply, infDist_syncSet_eq_norm (hc.le.trans hcd) hS_tj] at hdist_lt
  exact ⟨(by simpa using PiLp.norm_apply_le (errVec (liftToErrorState (ψ (t, j)))) 0 :
      |tauICoord (ψ (t, j)) - tauKCoord (ψ (t, j))| ≤ _).trans_lt hdist_lt,
    (by simpa using PiLp.norm_apply_le (errVec (liftToErrorState (ψ (t, j)))) 1 :
      |aICoord (ψ (t, j)) - aKCoord (ψ (t, j))| ≤ _).trans_lt hdist_lt⟩
end MainConvergenceTheorem
end Papers.arxiv_2210_10185
