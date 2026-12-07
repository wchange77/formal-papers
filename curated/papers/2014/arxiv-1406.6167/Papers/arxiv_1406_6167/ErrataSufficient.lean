module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_6167.Errata

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Section 4.2–4.3 Theorem and Corollary Counterexamples (`arXiv:1406.6167v1`)

This module constructs compiling counterexamples on genuine carriers satisfying all standing
assumptions of Huiping Li and Weisheng Yan, *Receding Horizon Control Based Consensus Scheme in
General Linear Multi-agent Systems* (`arXiv:1406.6167v1`), demonstrating the necessity of the
Theorem 3 and Corollary 1 repairs recorded in `Papers/arxiv-1406.6167/README.md`
(`## Formalization Notes`):

1. `erratum_thm3_counterexample` (Theorem 3, `Consensus_RHC_one_column.tex:406-414`): under the
   literal matrix-quadratic and operator-norm readings of eq. (17) omitting `l = 0`, consensus can
   still fail on a controllable 2D system over a 2-agent spanning-tree graph.
2. `erratum_cor1_counterexample` (Corollary 1, `Consensus_RHC_one_column.tex:515-525`): the 1D
   threshold `θ_i` and `l ≥ 1` bound eq. (22) are satisfied by a controllable 1D system over a
   2-agent spanning-tree graph that fails to reach consensus.

## Main declarations

- `Papers.«arxiv-1406.6167».erratum_thm3_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_cor1_counterexample`

## Source correspondence

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 4.2 Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), Section 4.3 Corollary 1
    (`Consensus_RHC_one_column.tex:515-525`).
-/

public section

open Filter
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1406_6167

/-! ### 1. Matrix-Norm, Inverse, and Consensus Helpers -/

section SufficientConditionCounterexamples

private noncomputable def scaledZToR64 (d : ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  d⁻¹ • M.map (Int.castRingHom ℝ)

private lemma scaledZToR64_apply (d : ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    scaledZToR64 d M i j = d⁻¹ * (M i j : ℝ) := rfl

private lemma l2_opNorm_le_sqrt_frob_2x2_err (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ≤ Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) := by
  let S := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2
  have hS : 0 ≤ S := by positivity
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
  have hfx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    ext i; simp [Matrix.ofLp_toEuclideanCLM]
  rw [hfx]
  have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hMx_sq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hcs : (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 ≤
      S * (x 0 ^ 2 + x 1 ^ 2) := by
    have h0 : (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * x 1 - M 0 1 * x 0)]
    have h1 : (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 ≤ (M 1 0 ^ 2 + M 1 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * x 1 - M 1 1 * x 0)]
    dsimp only [S]; linarith
  have hsq_le : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
    rw [hMx_sq, mul_pow, Real.sq_sqrt hS, hx_sq]; exact hcs
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x.ofLp)),
    mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x)]

private lemma thm3_inv_one_add_mul {P : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : P.IsSymm)
    {B : Matrix (Fin 2) (Fin 1) ℝ} (hB0 : B 0 0 = 1) (hB1 : B 1 0 = 2)
    {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R = 1)
    (s : ℝ) (hs_eq : s = 1 + (Bᵀ * P * B) 0 0) (hs_ne : s ≠ 0) :
    (1 + P * B * R⁻¹ * Bᵀ)⁻¹ =
      1 - s⁻¹ • (P * (B * Bᵀ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have hRinv : R⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [hR]
  rw [hRinv]
  have hsym10 : P 1 0 = P 0 1 := hsymm.apply 0 1
  have hs' : s = 1 + P 0 0 + 2 * P 0 1 + 2 * P 1 0 + 4 * P 1 1 := by
    rw [hs_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hB0, hB1]
    ring
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, hB0, hB1,
        smul_eq_mul]
      norm_num
      field_simp [hs_ne]
      rw [hs', hsym10]
      ring

private lemma thm3_inv_lqrControlHessian (P : Matrix (Fin 2) (Fin 2) ℝ)
    {B : Matrix (Fin 2) (Fin 1) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R = 1)
    (s : ℝ) (hs_eq : s = 1 + (Bᵀ * P * B) 0 0) (hs_ne : s ≠ 0) :
    (Matrix.lqrControlHessian B R P)⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hH : Matrix.lqrControlHessian B R P = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Matrix.lqrControlHessian_def, hR]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hs_eq]
  refine Matrix.inv_eq_right_inv ?_
  rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs_ne,
    one_smul]

private lemma mulVec_dot_self_le_sq_err (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have hv2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hMv2 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hfx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (WithLp.toLp 2 v) =
      WithLp.toLp 2 (M *ᵥ v) := by ext i; simp
  have hclm : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← hfx]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hclm 2
  rw [hMv2, mul_pow, hv2] at hsq; exact hsq

private lemma dot_mulVec_le_norm_err (W : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (W *ᵥ u) ≤ ‖W‖ * (u ⬝ᵥ u) := by
  have hinner : u ⬝ᵥ (W *ᵥ u) =
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 (W *ᵥ u)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, Fin.sum_univ_two]; ring
  have h1 := real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 (W *ᵥ u))
  have hfxW : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W (WithLp.toLp 2 u) =
      WithLp.toLp 2 (W *ᵥ u) := by ext i; simp
  have h2 : ‖WithLp.toLp 2 (W *ᵥ u)‖ ≤ ‖W‖ * ‖WithLp.toLp 2 u‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← hfxW]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) W).le_opNorm (WithLp.toLp 2 u)
  have hu2 : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [← hinner] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (WithLp.toLp 2 u))
  calc u ⬝ᵥ (W *ᵥ u) ≤ ‖WithLp.toLp 2 u‖ * (‖W‖ * ‖WithLp.toLp 2 u‖) := h1.trans h3
    _ = ‖W‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    _ = ‖W‖ * (u ⬝ᵥ u) := by rw [hu2]

private lemma erratum_thm3_not_consensus
    (Q QN : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosDef) (hQN : QN.PosDef)
    (P1_mat D1_mat : Matrix (Fin 2) (Fin 2) ℝ)
    (hP1_val : P1_mat = scaledZToR64 880019266688 (Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 8963582425729375 else -326779517698750)
      else (if j = 0 then -326779517698750 else 9453751702277500)))
    (hD1_val : D1_mat = scaledZToR64 13750301042 (Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -154589269788125 else 14792353658750)
      else (if j = 0 then 34172518736250 else -167087717737500))) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / 8 else -1 / 4) else (if j = 0 then 1 / 2 else -1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    Matrix.riccatiIter A B Q R QN 2 = P1_mat →
      rhcDelta A B Q QN R 1 2 = D1_mat →
      (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN 2))⁻¹ =
        (45472351183311063 / 880019266688 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) →
      ¬ AchievesConsensus (rhcClosedLoopTraj errataTwoCycleDigraph A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (errataTwoCycleDigraph.outDegree v : ℝ) • R) 3) := by
  intro A B R hP1_eq hD1_eq hS_inv hcons
  obtain ⟨_, _, hdeg, _, hmem2, _⟩ := errataTwoCycleDigraph_properties
  rw [thm_iff_repaired errataTwoCycleDigraph A B hQ.posSemidef hQN.posSemidef
    Matrix.PosDef.one (by omega) hdeg] at hcons
  have h2ne0 : (2 : ℂ) ≠ 0 := by norm_num
  have hstab2 := hcons.2 2 hmem2 h2ne0
  let AclZ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -40658807350022906 else -44601501190514188)
    else (if j = 0 then -35845263516734749 else -180147704747650502)
  let Acl_mat : Matrix (Fin 2) (Fin 2) ℝ := scaledZToR64 181889404733244252 AclZ
  have hBTA : Bᵀ * P1_mat * A = Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
      if j = 0 then (82632918937756875 : ℝ) / (8 * 880019266688)
      else (-82632918937756875 : ℝ) / (4 * 880019266688)) := by
    rw [hP1_val]
    ext i j; fin_cases i; fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, scaledZToR64_apply]
  have hBTD : Bᵀ * D1_mat = Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
      if j = 0 then (-86244232315625 : ℝ) / 13750301042
      else (-319383081816250 : ℝ) / 13750301042) := by
    rw [hD1_val]
    ext i j; fin_cases i; fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, scaledZToR64_apply]
  have hAcl_eq : A - B * rhcGainKPos A B Q QN R 3 + B * rhcGainGPos A B Q QN R 3 = Acl_mat := by
    rw [rhcGainKPos_def, rhcGainGPos_def, Matrix.lqrGain_def, show (3 - 1 : ℕ) = 2 by rfl]
    rw [hS_inv, hP1_eq, hD1_eq, Matrix.mul_assoc _ Bᵀ D1_mat, hBTA, hBTD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
    · norm_num [Matrix.mul_apply, A, B, Acl_mat, scaledZToR64_apply, AclZ]
  have hAcl_mode : (A - B * rhcGainKPos A B Q QN R 3).map Complex.ofRealHom +
      ((2 : ℂ) - 1) • (B * rhcGainGPos A B Q QN R 3).map Complex.ofRealHom =
      Acl_mat.map Complex.ofRealHom := by
    rw [← hAcl_eq, Matrix.map_add _ (map_add _), show ((2 : ℂ) - 1) = 1 by norm_num, one_smul]
  rw [hAcl_mode] at hstab2
  exact not_isComplexSchurStable_of_eval_neg_one_lt_zero Acl_mat
    (by norm_num [Acl_mat, scaledZToR64_apply, AclZ]) hstab2

/-! ### 2. Theorem 3 and Corollary 1 Counterexamples -/

/-- Refutation witness for matrix-quadratic and operator-norm conditions: on
`errataTwoCycleDigraph` with controllable 2D plant `A = [[1/8, -1/4], [1/2, -1]]`, `B = [1; 2]`,
`Q = 10000 • 1`, `QN = diag(200000, 100000)`, `R = 1`, `N = 3`, monotonicity
`QN - P(N - 1) ≻ 0` holds, and at every nonzero normalized Laplacian eigenvalue `μ = 2` both the
matrix-quadratic condition and the operator-norm condition omitting `l = 0` (using
`ρbar = ρ(M₁)`) hold, yet the closed-loop system fails to reach consensus (`A - B K + (2 - 1) B G`
has eigenvalue `< -1`). -/
theorem erratum_thm3_counterexample :
    let G := errataTwoCycleDigraph
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 8 else -1 / 4)
        else (if j = 0 then 1 / 2 else -1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (10000 : ℝ) • 1
    let QN : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 200000 else 0)
        else (if j = 0 then 0 else 100000)
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 3
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let S := Matrix.lqrControlHessian B R P₁
    let K := rhcGainKPos A B Q QN R N
    let Abar := A - B * K
    let Z := B * S⁻¹ * Bᵀ * P₁ * Abar
    let PiMat : Matrix (Fin 2) (Fin 2) ℝ := 1 + B * S⁻¹ * Bᵀ
    let Mstep := rhcDeltaStepMatrix A B Q QN R (N - 1)
    let ρbar : ℝ := 2933654227912784 / 15157450394437021
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      ρbar ^ (N - 1) • QN + ∑ l ∈ Finset.Ico 1 (N - 1), ρbar ^ l • Q
    G.IsLoopless ∧ (∀ i, 0 < G.outDegree i) ∧ G.reverse.IsQuasiStronglyConnected ∧
      Matrix.IsControllable A B ∧ Q.PosDef ∧ QN.PosDef ∧ R.PosDef ∧ 0 < N ∧
      (QN - Matrix.riccatiIter A B Q R QN 1).PosDef ∧
      (∀ ν ∈ spectrum ℂ (Mstep.map Complex.ofRealHom), ‖ν‖ ≤ ρbar) ∧
      (∃ ν ∈ spectrum ℂ (Mstep.map Complex.ofRealHom), ‖ν‖ = ρbar) ∧
      (∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
        (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (PiMatᵀ * W * PiMat)).PosDef ∧
        ‖Z‖ ^ 2 + ‖μ - 1‖ ^ 2 * ‖PiMat‖ ^ 2 * ‖W‖ < 10000) ∧
      ¬ AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  intro G A B Q QN R N P₁ S K Abar Z PiMat Mstep ρbar W
  obtain ⟨hloop, _, hdeg, hconn, _, heig⟩ := errataTwoCycleDigraph_properties
  have hB0 : B 0 0 = 1 := by simp [B]
  have hB1 : B 1 0 = 2 := by simp [B]
  have hR1 : R = 1 := rfl
  have hctrl : Matrix.IsControllable A B := by
    refine isControllable_finTwo_col A B ?_
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B]
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hQN : QN.PosDef :=
    posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN])
      (by norm_num [QN]) (by norm_num [QN])
  have hR : R.PosDef := Matrix.PosDef.one
  let P2Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 7250038125 else -2500056250)
    else (if j = 0 then -2500056250 else 11000122500)
  let P2 : Matrix (Fin 2) (Fin 2) ℝ := scaledZToR64 600001 P2Z
  have hP2_eq : Matrix.riccatiIter A B Q R QN 1 = P2 := by
    have hHinv : (Matrix.lqrControlHessian B R QN)⁻¹ = (1 / 600001 : ℝ) • 1 := by
      simpa only [one_div] using thm3_inv_lqrControlHessian QN hR1 600001
        (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, QN]) (by norm_num)
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def]
    change Q + Aᵀ * QN * A - Aᵀ * QN * B * (Matrix.lqrControlHessian B R QN)⁻¹ * (Bᵀ * QN * A) = _
    rw [hHinv]
    ext i j; fin_cases i <;> fin_cases j <;>
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, Q, QN, P2, scaledZToR64_apply, P2Z]
  have hgap : (QN - Matrix.riccatiIter A B Q R QN 1).PosDef := by
    rw [hP2_eq]
    refine posDef_of_twoByTwo
      (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.sub_apply, QN, P2, scaledZToR64_apply, P2Z])
      (by norm_num [Matrix.sub_apply, QN, P2, scaledZToR64_apply, P2Z])
      (by norm_num [Matrix.sub_apply, QN, P2, scaledZToR64_apply, P2Z])
  let P1Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 8963582425729375 else -326779517698750)
    else (if j = 0 then -326779517698750 else 9453751702277500)
  let P1_mat : Matrix (Fin 2) (Fin 2) ℝ := scaledZToR64 880019266688 P1Z
  have hP1_eq : P₁ = P1_mat := by
    have hs2 : (41250903126 : ℝ) / 600001 = 1 + (Bᵀ * P2 * B) 0 0 := by
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, P2, scaledZToR64_apply, P2Z]
    have hH2inv : (Matrix.lqrControlHessian B R P2)⁻¹ =
        (600001 / 41250903126 : ℝ) • 1 := by
      simpa only [inv_div] using
        thm3_inv_lqrControlHessian P2 hR1 (41250903126 / 600001 : ℝ) hs2 (by norm_num)
    have hP1_step : P₁ = Matrix.riccatiStep A B Q R P2 := by
      dsimp only [P₁]; rw [show N - 1 = 2 by rfl, Matrix.riccatiIter_succ, hP2_eq]
    rw [hP1_step, Matrix.riccatiStep_def]
    change Q + Aᵀ * P2 * A - Aᵀ * P2 * B * (Matrix.lqrControlHessian B R P2)⁻¹ * (Bᵀ * P2 * A) = _
    rw [hH2inv]
    ext i j; fin_cases i <;> fin_cases j <;>
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, Q, P2, P1_mat, scaledZToR64_apply,
        P2Z, P1Z]
  let D1Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -154589269788125 else 14792353658750)
    else (if j = 0 then 34172518736250 else -167087717737500)
  let D1_mat : Matrix (Fin 2) (Fin 2) ℝ := scaledZToR64 13750301042 D1Z
  have hD1_eq : rhcDelta A B Q QN R 1 (N - 1) = D1_mat := by
    have hP0_eq : rhcP A B Q QN R 1 0 = QN := rhcP_zero A B Q QN R 1
    have hP1'_eq : rhcP A B Q QN R 1 1 = P2 := by
      have h := smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1)
        hQ.posSemidef hQN.posSemidef hR 1
      simpa only [one_smul, hP2_eq] using h
    have hD0_eq : rhcDelta A B Q QN R 1 0 = -QN := rhcDelta_zero A B Q QN R 1
    have hMinv0 : (1 + QN * B * R⁻¹ * Bᵀ)⁻¹ =
        1 - (1 / 600001 : ℝ) • (QN * (B * Bᵀ)) := by
      simpa only [one_div] using thm3_inv_one_add_mul hQN.1.isSymm hB0 hB1 hR1 600001
        (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, QN]) (by norm_num)
    let D1_0Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3999965000 else -5000050000)
      else (if j = 0 then -19999950000 else 4000090000)
    have hD_step1 : rhcDelta A B Q QN R 1 1 = scaledZToR64 600001 D1_0Z := by
      rw [rhcDelta_succ, one_smul, hP0_eq, hD0_eq, hMinv0]
      ext i j; fin_cases i <;> fin_cases j <;>
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, Q, QN, scaledZToR64_apply, D1_0Z]
    have hP2_symm : P2.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P2, scaledZToR64_apply, P2Z]
    have hMinv1 : (1 + P2 * B * R⁻¹ * Bᵀ)⁻¹ =
        1 - (600001 / 41250903126 : ℝ) • (P2 * (B * Bᵀ)) := by
      simpa only [inv_div] using
        thm3_inv_one_add_mul hP2_symm hB0 hB1 hR1 (41250903126 / 600001 : ℝ)
          (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, P2, scaledZToR64_apply, P2Z])
          (by norm_num)
    change rhcDelta A B Q QN R 1 2 = D1_mat
    rw [rhcDelta_succ, one_smul, hP1'_eq, hD_step1, hMinv1]
    ext i j; fin_cases i <;> fin_cases j <;>
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, Q, P2, D1_mat, scaledZToR64_apply,
        P2Z, D1_0Z, D1Z]
  let s_val : ℝ := 45472351183311063 / 880019266688
  have hs_eq : s_val = 1 + (Bᵀ * P₁ * B) 0 0 := by
    rw [hP1_eq]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, P1_mat, scaledZToR64_apply, P1Z, s_val]
  have hS_inv : S⁻¹ = s_val⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    thm3_inv_lqrControlHessian P₁ hR1 s_val hs_eq (by norm_num [s_val])
  have hP1_symm : P₁.IsSymm := by
    rw [hP1_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P1_mat, scaledZToR64_apply, P1Z]
  have hMstep_eq : Mstep = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (-6193427959074302 : ℝ) / 60629801577748084
        else (2770594476288417 : ℝ) / 60629801577748084)
      else (if j = 0 then (12386855918148604 : ℝ) / 60629801577748084
        else (-5541188952576834 : ℝ) / 60629801577748084)) := by
    have hMinv : (1 + P₁ * B * R⁻¹ * Bᵀ)⁻¹ = 1 - s_val⁻¹ • (P₁ * (B * Bᵀ)) :=
      thm3_inv_one_add_mul hP1_symm hB0 hB1 hR1 s_val hs_eq (by norm_num [s_val])
    dsimp only [Mstep]
    rw [rhcDeltaStepMatrix_def, hMinv, hP1_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, P1_mat, scaledZToR64_apply, P1Z, s_val]
  have hM_char : Mstep.charpoly = Polynomial.X * (Polynomial.X + Polynomial.C ρbar) := by
    rw [hMstep_eq, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
      not_false_eq_true, Matrix.of_apply, ↓reduceIte]
    have htr : (-6193427959074302 : ℝ) / 60629801577748084 +
        (-5541188952576834 : ℝ) / 60629801577748084 = -ρbar := by
      dsimp only [ρbar]; norm_num
    have hdet : ((-6193427959074302 : ℝ) / 60629801577748084) *
          ((-5541188952576834 : ℝ) / 60629801577748084) -
        ((2770594476288417 : ℝ) / 60629801577748084) *
          ((12386855918148604 : ℝ) / 60629801577748084) = 0 := by norm_num
    have hC1 : Polynomial.C ((-6193427959074302 : ℝ) / 60629801577748084) +
        Polynomial.C ((-5541188952576834 : ℝ) / 60629801577748084) = -Polynomial.C ρbar := by
      rw [← map_add, htr, map_neg]
    have hC2 : Polynomial.C ((-6193427959074302 : ℝ) / 60629801577748084) *
          Polynomial.C ((-5541188952576834 : ℝ) / 60629801577748084) -
        Polynomial.C ((2770594476288417 : ℝ) / 60629801577748084) *
          Polynomial.C ((12386855918148604 : ℝ) / 60629801577748084) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, hdet, map_zero]
    linear_combination -Polynomial.X * hC1 + hC2
  have hM_spec_le : ∀ ν ∈ spectrum ℂ (Mstep.map Complex.ofRealHom), ‖ν‖ ≤ ρbar := by
    intro ν hν
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hM_char, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hν
    rcases hν with rfl | hneg
    · simp only [norm_zero]; dsimp only [ρbar]; positivity
    · have hνeq : ν = ((-ρbar : ℝ) : ℂ) := by
        have := add_eq_zero_iff_eq_neg.mp hneg; simpa using this
      rw [hνeq, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by dsimp only [ρbar]; norm_num)]
  have hM_spec_ex : ∃ ν ∈ spectrum ℂ (Mstep.map Complex.ofRealHom), ‖ν‖ = ρbar := by
    refine ⟨((-ρbar : ℝ) : ℂ), ?_, ?_⟩
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hM_char]
      simp [Polynomial.IsRoot.def]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by dsimp only [ρbar]; norm_num)]
  have hW_eq : W = ρbar ^ 2 • QN + ρbar • Q := by
    dsimp only [W]
    rw [show N - 1 = 2 by rfl, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  have hW_norm : ‖W‖ ≤ 9468 := by
    have hw00 : W 0 0 ≤ 9468 := by
      rw [hW_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, QN, Q]
      norm_num [ρbar]
    have hw11 : W 1 1 ≤ 5704 := by
      rw [hW_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, QN, Q]
      norm_num [ρbar]
    have hw00_nn : 0 ≤ W 0 0 := by
      rw [hW_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, QN, Q]
      norm_num [ρbar]
    have hw11_nn : 0 ≤ W 1 1 := by
      rw [hW_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, QN, Q]
      norm_num [ρbar]
    have hw01 : W 0 1 = 0 := by rw [hW_eq]; simp [QN, Q]
    have hw10 : W 1 0 = 0 := by rw [hW_eq]; simp [QN, Q]
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hfx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W x =
        WithLp.toLp 2 (W *ᵥ x.ofLp) := by ext i; simp [Matrix.ofLp_toEuclideanCLM]
    rw [hfx]
    have hx_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hWx_sq : ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ^ 2 =
        W 0 0 ^ 2 * x.ofLp 0 ^ 2 + W 1 1 ^ 2 * x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw01, hw10, Real.norm_eq_abs, mul_pow]
    have h0 : W 0 0 ^ 2 ≤ 9468 ^ 2 := pow_le_pow_left₀ hw00_nn hw00 2
    have h1 : W 1 1 ^ 2 ≤ 9468 ^ 2 := pow_le_pow_left₀ hw11_nn (by linarith) 2
    have h0x := mul_le_mul_of_nonneg_right h0 (sq_nonneg (x.ofLp 0))
    have h1x := mul_le_mul_of_nonneg_right h1 (sq_nonneg (x.ofLp 1))
    have hsq_le : ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ^ 2 ≤ (9468 * ‖x‖) ^ 2 := by
      rw [hWx_sq, mul_pow, hx_sq]; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ x.ofLp)), norm_nonneg x]
  have hBPA_bd : ∀ j : Fin 2, |(Bᵀ * P₁ * A) 0 j| ≤ 25000 := fun j ↦ by
    rw [hP1_eq]
    fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, P1_mat, scaledZToR64_apply, P1Z]
  have hs_ge : 50000 ≤ s_val := by dsimp only [s_val]; norm_num
  have hZ_eq : Z = (s_val⁻¹ ^ 2) • (B * (Bᵀ * P₁ * A)) := by
    have hBTB : Bᵀ * P₁ * B = (s_val - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b
      rw [hP1_eq]
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, P1_mat, scaledZToR64_apply, P1Z, s_val]
    have hBTAbar : Bᵀ * P₁ * Abar = s_val⁻¹ • (Bᵀ * P₁ * A) := by
      dsimp only [Abar, K]
      rw [rhcGainKPos_def, Matrix.lqrGain_def, hS_inv, Matrix.mul_sub]
      have h1 : Bᵀ * P₁ * (B * (s_val⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Bᵀ * P₁ * A))) =
          ((s_val - 1) * s_val⁻¹) • (Bᵀ * P₁ * A) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← Matrix.mul_assoc]
        rw [hBTB]; simp only [Matrix.smul_mul, Matrix.one_mul]; rw [smul_smul, mul_comm s_val⁻¹]
      rw [h1]; ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [(by linarith : s_val ≠ 0)]; ring
    dsimp only [Z]
    rw [Matrix.mul_assoc _ P₁ Abar, Matrix.mul_assoc _ Bᵀ _, ← Matrix.mul_assoc Bᵀ P₁ Abar,
      hBTAbar, Matrix.mul_assoc B S⁻¹ _, hS_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
  have hZ_entry : ∀ i j : Fin 2, |Z i j| ≤ 1 / 100 := fun i j ↦ by
    have h0j : |(B * (Bᵀ * P₁ * A)) i j| ≤ 50000 := by
      have hi : |(B i 0 : ℝ)| ≤ 2 := by fin_cases i <;> norm_num [B]
      have hij : (B * (Bᵀ * P₁ * A)) i j = B i 0 * (Bᵀ * P₁ * A) 0 j := by
        simp [Matrix.mul_apply]
      rw [hij, abs_mul]
      exact (mul_le_mul hi (hBPA_bd j) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hs_inv2 : s_val⁻¹ ^ 2 ≤ (1 / 50000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
        (inv_le_of_inv_le₀ (by norm_num) (by linarith)) 2
    rw [hZ_eq, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc s_val⁻¹ ^ 2 * |(B * (Bᵀ * P₁ * A)) i j|
        ≤ (1 / 50000 : ℝ) ^ 2 * 50000 := mul_le_mul hs_inv2 h0j (abs_nonneg _) (by positivity)
      _ ≤ 1 / 100 := by norm_num
  have hZ_norm : ‖Z‖ ≤ 1 := by
    refine le_trans (l2_opNorm_le_sqrt_frob_2x2_err Z) (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    have hsq : ∀ i j : Fin 2, Z i j ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := fun i j ↦ by
      rw [← sq_abs (Z i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_entry i j) 2
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have hPi_diff : ‖PiMat - 1‖ ≤ 1 / 10000 := by
    have hpeq : PiMat - 1 = s_val⁻¹ • (B * Bᵀ) := by
      dsimp only [PiMat]; rw [hS_inv]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, add_sub_cancel_left]
    rw [hpeq]
    refine le_trans (l2_opNorm_le_sqrt_frob_2x2_err _) (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    have hfrob : (s_val⁻¹ • (B * Bᵀ)) 0 0 ^ 2 + (s_val⁻¹ • (B * Bᵀ)) 0 1 ^ 2 +
        (s_val⁻¹ • (B * Bᵀ)) 1 0 ^ 2 + (s_val⁻¹ • (B * Bᵀ)) 1 1 ^ 2 = 25 * s_val⁻¹ ^ 2 := by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, B]
      ring
    have hs_inv2 : s_val⁻¹ ^ 2 ≤ (1 / 50000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
        (inv_le_of_inv_le₀ (by norm_num) (by linarith)) 2
    rw [hfrob]; linarith
  have hPi_norm : ‖PiMat‖ ≤ 1 + 1 / 10000 := by
    calc ‖PiMat‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (PiMat - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖PiMat - 1‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 10000 := add_le_add (by simp) hPi_diff
  have hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (PiMatᵀ * W * PiMat)).PosDef ∧
      ‖Z‖ ^ 2 + ‖μ - 1‖ ^ 2 * ‖PiMat‖ ^ 2 * ‖W‖ < 10000 := by
    intro μ hμ hμ0
    rw [heig μ hμ hμ0]
    have hnorm2 : ‖(2 : ℂ) - 1‖ ^ 2 = 1 := by norm_num
    have hZ_sq : ‖Z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Z]
    have hPi_sq : ‖PiMat‖ ^ 2 ≤ (10001 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hnum_lt : ‖Z‖ ^ 2 + ‖(2 : ℂ) - 1‖ ^ 2 * ‖PiMat‖ ^ 2 * ‖W‖ < 10000 := by
      rw [hnorm2, one_mul]
      have hm : ‖PiMat‖ ^ 2 * ‖W‖ ≤ (10001 / 10000 : ℝ) ^ 2 * 9468 :=
        mul_le_mul hPi_sq hW_norm (norm_nonneg _) (by positivity)
      linarith
    have hmat_pd : (Q - Zᵀ * Z - (‖(2 : ℂ) - 1‖ ^ 2) • (PiMatᵀ * W * PiMat)).PosDef := by
      have hsymm : (Q - Zᵀ * Z - (‖(2 : ℂ) - 1‖ ^ 2) • (PiMatᵀ * W * PiMat)).IsSymm := by
        have hZtr : (Zᵀ * Z).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
        have hWsym : W.IsSymm := by
          rw [hW_eq]; exact (hQN.1.isSymm.smul _).add (hQ.1.isSymm.smul _)
        have hPitr : (PiMatᵀ * W * PiMat).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hWsym.eq, Matrix.mul_assoc]
        exact (hQ.1.isSymm.sub hZtr).sub (hPitr.smul _)
      refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm, fun v hv ↦ ?_⟩
      have hvv : 0 < v ⬝ᵥ v := by
        simpa [star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hv
      have hQ_v : v ⬝ᵥ (Q *ᵥ v) = 10000 * (v ⬝ᵥ v) := by
        simp [Q, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hZ_v : v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ ‖Z‖ ^ 2 * (v ⬝ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        exact mulVec_dot_self_le_sq_err Z v
      have hW_v : v ⬝ᵥ ((PiMatᵀ * W * PiMat) *ᵥ v) ≤ (‖PiMat‖ ^ 2 * ‖W‖) * (v ⬝ᵥ v) := by
        have hquad : v ⬝ᵥ ((PiMatᵀ * W * PiMat) *ᵥ v) = (PiMat *ᵥ v) ⬝ᵥ (W *ᵥ (PiMat *ᵥ v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        calc v ⬝ᵥ ((PiMatᵀ * W * PiMat) *ᵥ v) = (PiMat *ᵥ v) ⬝ᵥ (W *ᵥ (PiMat *ᵥ v)) := hquad
          _ ≤ ‖W‖ * ((PiMat *ᵥ v) ⬝ᵥ (PiMat *ᵥ v)) := dot_mulVec_le_norm_err W (PiMat *ᵥ v)
          _ ≤ ‖W‖ * (‖PiMat‖ ^ 2 * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left (mulVec_dot_self_le_sq_err PiMat v) (norm_nonneg _)
          _ = (‖PiMat‖ ^ 2 * ‖W‖) * (v ⬝ᵥ v) := by ring
      have hlt' : ‖Z‖ ^ 2 + ‖PiMat‖ ^ 2 * ‖W‖ < 10000 := by
        simpa only [hnorm2, one_mul] using hnum_lt
      have hmul_lt : (‖Z‖ ^ 2 + ‖PiMat‖ ^ 2 * ‖W‖) * (v ⬝ᵥ v) < 10000 * (v ⬝ᵥ v) :=
        mul_lt_mul_of_pos_right hlt' hvv
      have hstar : star v = v := rfl
      rw [hstar, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, hQ_v,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hnorm2, one_mul]
      linarith
    exact ⟨hmat_pd, hnum_lt⟩
  have hnot_cons : ¬ AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
      (fun v ↦ (G.outDegree v : ℝ) • R) N) :=
    erratum_thm3_not_consensus Q QN hQ hQN P1_mat D1_mat rfl rfl hP1_eq hD1_eq hS_inv
  exact ⟨hloop, hdeg, hconn, hctrl, hQ, hQN, hR, by omega, hgap, hM_spec_le, hM_spec_ex, hcond,
    hnot_cons⟩

/-- Refutation witness for 1D modulus consensus criterion: on `errataTwoCycleDigraph` with
controllable 1D plant `a = -2`, `b = 2`, `q = 1`, `qN = 2`, `r = 1`, `N = 1`, the monotonicity
condition `p(0) < qN` (`17 / 9 < 2`) holds and the threshold inequality omitting `l = 0` and
`b^2 / (r + b^2 p₁)` holds at `μ = 2` (`2 < 7`), yet the system fails to reach consensus
(`A - B K + (2 - 1) B G = -10 / 9`). -/
theorem erratum_cor1_counterexample :
    let G := errataTwoCycleDigraph
    let a : ℝ := -2
    let b : ℝ := 2
    let q : ℝ := 1
    let qN : ℝ := 2
    let r : ℝ := 1
    let N : ℕ := 1
    let p₁ := riccati1D a b q qN r (N - 1)
    let ac := a * r / (r + b ^ 2 * p₁)
    G.IsLoopless ∧ (∀ i, 0 < G.outDegree i) ∧ G.reverse.IsQuasiStronglyConnected ∧
      Matrix.IsControllable (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      0 < q ∧ 0 < qN ∧ 0 < r ∧ 0 < N ∧ riccati1D a b q qN r 1 < qN ∧
      (∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
        let lhs := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.Ico 1 (N - 1), |ac| ^ l * q
        let thetaPaper := |a * r| *
          (Real.sqrt ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2 * ac ^ 2) -
            |1 - μ.re| * ac ^ 2) / ((1 - μ.re) ^ 2 * ac ^ 2 + μ.im ^ 2)
        lhs < thetaPaper) ∧
      ¬ AchievesConsensus (rhcClosedLoopTraj G
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ qN • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (G.outDegree v : ℝ) • (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))) N) := by
  intro G a b q qN r N p₁ ac
  obtain ⟨hloop, _, hdeg, hconn, hmem2, heig⟩ := errataTwoCycleDigraph_properties
  have hctrl : Matrix.IsControllable (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    isControllable_finOne _ _ (by norm_num [b])
  have hmono : riccati1D a b q qN r 1 < qN := by
    norm_num [riccati1D_succ, riccati1D_zero, a, b, q, qN, r]
  have hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.Ico 1 (N - 1), |ac| ^ l * q <
        |a * r| * (Real.sqrt ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2 * ac ^ 2) -
          |1 - μ.re| * ac ^ 2) / ((1 - μ.re) ^ 2 * ac ^ 2 + μ.im ^ 2) := by
    intro μ hμ hμ0
    rw [heig μ hμ hμ0]
    have hico : Finset.Ico 1 (N - 1) = ∅ := by simp [N]
    have hac : ac = -2 / 9 := by norm_num [ac, p₁, riccati1D_zero, a, b, qN, r, N]
    rw [hico, Finset.sum_empty, add_zero, hac]
    have hsqrt : Real.sqrt ((1 - (-2 / 9 : ℝ) ^ 2) * (2 : ℂ).im ^ 2 +
        (1 - (2 : ℂ).re) ^ 2 * (-2 / 9 : ℝ) ^ 2) = 2 / 9 := by
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      rw [show (1 - (-2 / 9 : ℝ) ^ 2) * 0 ^ 2 + (1 - 2) ^ 2 * (-2 / 9 : ℝ) ^ 2 =
        (2 / 9 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Complex.re_ofNat, Complex.im_ofNat] at hsqrt ⊢
    rw [hsqrt]; norm_num [a, r, qN, N]
  have hnot : ¬ AchievesConsensus (rhcClosedLoopTraj G
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ qN • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun v ↦ (G.outDegree v : ℝ) • (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))) N) := by
    intro hcons
    rw [thm_iff_repaired G _ _ (Matrix.PosDef.one.posSemidef.smul (by norm_num [q]))
      (Matrix.PosDef.one.posSemidef.smul (by norm_num [qN]))
      (Matrix.PosDef.one.smul (by norm_num [r])) (by omega) hdeg] at hcons
    have hstab2 := hcons.2 2 hmem2 (by norm_num)
    let A1 : Matrix (Fin 1) (Fin 1) ℝ := a • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B1 : Matrix (Fin 1) (Fin 1) ℝ := b • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Q1 : Matrix (Fin 1) (Fin 1) ℝ := q • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let QN1 : Matrix (Fin 1) (Fin 1) ℝ := qN • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let R1 : Matrix (Fin 1) (Fin 1) ℝ := r • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hHinv : (Matrix.lqrControlHessian B1 R1 (Matrix.riccatiIter A1 B1 Q1 R1 QN1 (N - 1)))⁻¹ =
        (1 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.lqrControlHessian_def, Nat.sub_self, Matrix.riccatiIter_zero]
      ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, B1, R1, QN1, b, r, qN]
    have hK : rhcGainKPos A1 B1 Q1 QN1 R1 N = (-8 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [rhcGainKPos_def, Matrix.lqrGain_def, hHinv, Nat.sub_self, Matrix.riccatiIter_zero]
      ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, A1, B1, QN1, a, b, qN]
    have hG : rhcGainGPos A1 B1 Q1 QN1 R1 N = (-4 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [rhcGainGPos_def, hHinv, Nat.sub_self, rhcDelta_zero]
      ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, B1, QN1, b, qN]
    have hmat : (A1 - B1 * rhcGainKPos A1 B1 Q1 QN1 R1 N).map Complex.ofRealHom +
        ((2 : ℂ) - 1) • (B1 * rhcGainGPos A1 B1 Q1 QN1 R1 N).map Complex.ofRealHom =
        (-10 / 9 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hK, hG]; ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, A1, B1, a, b]
    rw [hmat, isComplexSchurStable_smul_one_finOne_iff] at hstab2
    norm_num at hstab2
  exact ⟨hloop, hdeg, hconn, hctrl, by norm_num, by norm_num, by norm_num, by omega, hmono,
    hcond, hnot⟩

end SufficientConditionCounterexamples

end Papers.arxiv_1406_6167
