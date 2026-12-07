module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Pavlov, Iman Shames, Chris Manzie,
   "Interior Point Differential Dynamic Programming", arXiv:2004.12710 (v1),
   https://arxiv.org/abs/2004.12710v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_12710.FeasibleIPDDP

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Local Quadratic Convergence of Feasible-IPDDP

Formalization of Theorem 2 (, `\eqref{thm1:eq}`, `\eqref{taylor}`, lines 449–513
of `ms.tex`, `arXiv:2004.12710v1`): local positive definiteness,
backward quadratic value/policy Taylor bounds, and `feasible_local_quadratic_convergence` (with
strict-iterate and `feasToEuclidean` $L^2$ corollaries).
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2004_12710

/-! ### 1. Sphere Compactness and Local Positive Definiteness -/

private lemma cAt_mNorm {X α β : Type*} [TopologicalSpace X] [Fintype α] [Fintype β]
    {A : X → Matrix α β ℝ} {x₀ : X} (hA : ContinuousAt A x₀) : ContinuousAt (fun x ↦ ‖A x‖) x₀ := by
  simpa only [Matrix.norm_def, Function.comp_def, id_eq] using
    (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
      (continuous_id.matrix_elem i j).continuousAt.comp hA).norm

private lemma abs_dotProduct_le_card_mul_norm {d : ℕ} (u v : Fin d → ℝ) :
    |u ⬝ᵥ v| ≤ (d : ℝ) * ‖u‖ * ‖v‖ := by
  rw [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (abs_mul (u i) (v i)).trans_le (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
      (abs_nonneg _) (norm_nonneg _))).trans_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- If a matrix-valued map $M : X \to \mathbb{R}^{d \times d}$ is continuous at $x_0$, symmetric
in a neighborhood of $x_0$, and positive definite at $x_0$, then $M(x)$ is positive definite in
a neighborhood of $x_0$. -/
theorem eventually_posDef_of_symm_of_continuousAt {X : Type*} [TopologicalSpace X] {d : ℕ}
    {M : X → Matrix (Fin d) (Fin d) ℝ} {x₀ : X}
    (hcont : ContinuousAt M x₀) (hPos : (M x₀).PosDef)
    (hsymm : ∀ᶠ x in 𝓝 x₀, (M x).IsSymm) : ∀ᶠ x in 𝓝 x₀, (M x).PosDef := by
  classical
  cases isEmpty_or_nonempty (Fin d) with
  | inl hd =>
      exact hsymm.mono fun x hx ↦ (posDef_iff_isSymm_and_dotProduct_mulVec_pos _).2
        ⟨hx, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  | inr hd =>
      have hv₀ : Pi.single (Classical.arbitrary (Fin d)) (1 : ℝ) ∈
          Metric.sphere (0 : Fin d → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
      obtain ⟨v_min, hv_minS, hv_min⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn
        ⟨_, hv₀⟩
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn
      let m₀ : ℝ := v_min ⬝ᵥ (M x₀ *ᵥ v_min)
      have hm₀ : 0 < m₀ := ((posDef_iff_isSymm_and_dotProduct_mulVec_pos _).1 hPos).2 _ fun h ↦
        absurd (by simpa [h] using mem_sphere_zero_iff_norm.1 hv_minS : (0 : ℝ) = 1) zero_ne_one
      let δ : ℝ := m₀ / (2 * ((d : ℝ) ^ 2 + 1))
      have hδ : 0 < δ := by positivity
      have hball : ∀ᶠ x in 𝓝 x₀, ‖M x - M x₀‖ < δ :=
        (cAt_mNorm (hcont.fun_sub continuousAt_const)).eventually_lt continuousAt_const
          (by simpa only [sub_self, norm_zero] using hδ)
      filter_upwards [hsymm, hball] with x hxsymm hxball
      refine (posDef_iff_isSymm_and_dotProduct_mulVec_pos _).2 ⟨hxsymm, fun v hv ↦ ?_⟩
      let r : ℝ := ‖v‖; have hr : 0 < r := norm_pos_iff.2 hv; let u : Fin d → ℝ := r⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      have hdx_lt : (d : ℝ) ^ 2 * ‖M x - M x₀‖ < m₀ / 2 := by
        refine (mul_le_mul_of_nonneg_left hxball.le (sq_nonneg _)).trans_lt ?_
        dsimp [δ]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg (d : ℝ)]
      have hu_pos : 0 < u ⬝ᵥ (M x *ᵥ u) := by
        have herr : |u ⬝ᵥ ((M x - M x₀) *ᵥ u)| ≤ (d : ℝ) ^ 2 * ‖M x - M x₀‖ :=
          (abs_dotProduct_le_card_mul_norm _ _).trans ((mul_le_mul_of_nonneg_left
            ((norm_mulVec_le (M x - M x₀) u).trans_eq (by rw [hu_norm, mul_one]))
            (by positivity)).trans_eq (by rw [hu_norm, mul_one]; ring))
        linarith [show m₀ ≤ u ⬝ᵥ (M x₀ *ᵥ u) from hv_min (mem_sphere_zero_iff_norm.2 hu_norm),
          (abs_le.1 herr).1, show u ⬝ᵥ (M x *ᵥ u) = u ⬝ᵥ (M x₀ *ᵥ u) +
            u ⬝ᵥ ((M x - M x₀) *ᵥ u) from by simp [Matrix.sub_mulVec, dotProduct_sub]]
      have hv_eq : v ⬝ᵥ (M x *ᵥ v) = r ^ 2 * (u ⬝ᵥ (M x *ᵥ u)) := by
        conv_lhs => rw [show v = r • u from by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hv_eq]; positivity

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 2. Local Regularity Ball and Uniform Continuity Bounds -/

private lemma stageQModel_Qs_eq (P : OptimalControlProblem n m l N) (x u s Vx' Vxx') :
    (P.stageQModel x u s Vx' Vxx').Qs = P.c x u := funext (stageQModel_Qs _ _ _ _ _ _)
private lemma stageQModel_Qx_eq (P : OptimalControlProblem n m l N) (x u s Vx' Vxx') :
    (P.stageQModel x u s Vx' Vxx').Qx = P.stageLagrangianX x u s + (jacobianX P.f x u)ᵀ *ᵥ Vx' :=
  funext (stageQModel_Qx _ _ _ _ _ _)
private lemma stageQModel_Qu_eq (P : OptimalControlProblem n m l N) (x u s Vx' Vxx') :
    (P.stageQModel x u s Vx' Vxx').Qu = P.stageLagrangianU x u s + (jacobianU P.f x u)ᵀ *ᵥ Vx' :=
  funext (stageQModel_Qu _ _ _ _ _ _)

private lemma norm_diagMat_mulVec_le {d : ℕ} (v w : Fin d → ℝ) : ‖diagMat v *ᵥ w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [diagMat_mulVec, pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
  intro i; rw [hadamardProd_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (abs_nonneg _) (norm_nonneg _)

private lemma norm_x_sub_le (w wStar : FeasTuple n m l N) (t : Fin (N + 1)) :
    ‖w.x t - wStar.x t‖ ≤ ‖w - wStar‖ := by
  rw [FeasTuple.x_def]; exact (norm_le_pi_norm (w.1 - wStar.1) t).trans (le_max_left _ _)
private lemma norm_s_sub_le (w wStar : FeasTuple n m l N) (t : Fin N) :
    ‖w.s t - wStar.s t‖ ≤ ‖w - wStar‖ := by
  rw [FeasTuple.s_def]
  exact ((norm_le_pi_norm (w.2.2 - wStar.2.2) t).trans (le_max_right _ _)).trans (le_max_right _ _)
private lemma norm_xu_sub_le (w wStar : FeasTuple n m l N) (t : Fin N) :
    ‖(wStar.x t.castSucc - w.x t.castSucc, wStar.u t - w.u t)‖ ≤ ‖w - wStar‖ := by
  rw [Prod.norm_def, norm_sub_rev (wStar.x t.castSucc), norm_sub_rev (wStar.u t), FeasTuple.u_def]
  exact max_le (norm_x_sub_le w wStar t.castSucc)
    (((norm_le_pi_norm (w.2.1 - wStar.2.1) t).trans (le_max_left _ _)).trans (le_max_right _ _))
private lemma mem_closedBall_xu {w wStar : FeasTuple n m l N} {ε : ℝ}
    (hw : w ∈ Metric.closedBall wStar ε) (t : Fin N) :
    (w.x t.castSucc, w.u t) ∈ Metric.closedBall (wStar.x t.castSucc, wStar.u t) ε := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢; rw [norm_sub_rev]
  exact (norm_xu_sub_le w wStar t).trans hw

private lemma feasValueStep_snd_isSymm (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) {Vnext : ValueModel n}
    (hVxx : Vnext.2.IsSymm) (hC : IsUnit (diagMat (P.c x u)))
    (hH : (feasHatQOfQ (P.stageQModel x u s Vnext.1 Vnext.2) s
      (P.compResidual μ x u s)).hatQuu.PosDef) :
    (P.feasValueStep μ x u s Vnext).2.IsSymm := by
  let Q := P.stageQModel x u s Vnext.1 Vnext.2; let r := P.compResidual μ x u s
  let H := feasHatQOfQ Q s r
  rw [feasValueStep_def]; dsimp only
  rw [feasCoeffsOfQ_beta_eq (by rw [stageQModel_Qs_eq]; exact hC) hH.isUnit,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, FeasHatQ.hatQux_def]
  refine (feasHatQOfQ_hatQxx_isSymm (P.stageQModel_Qxx_isSymm hP x u s Vnext.1 hVxx) s r).add
    (Matrix.IsSymm.neg ?_)
  change (H.hatQxu * H.hatQuu⁻¹ * H.hatQxuᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.1 hH.isHermitian).eq,
    Matrix.mul_assoc]

private lemma cAt_mMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {A : X → Matrix α β ℝ} {B : X → Matrix β γ ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) : ContinuousAt (fun x ↦ A x * B x) x₀ :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)
private lemma cAt_mTrans {X α β : Type*} [TopologicalSpace X] {A : X → Matrix α β ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) : ContinuousAt (fun x ↦ (A x)ᵀ) x₀ :=
  continuous_id.matrix_transpose.continuousAt.comp hA
private lemma cAt_diag {X : Type*} [TopologicalSpace X] {d : ℕ} {v : X → Fin d → ℝ} {x₀ : X}
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ diagMat (v x)) x₀ := by
  simp_rw [diagMat_def]; exact continuous_id.matrix_diagonal.continuousAt.comp hv
private lemma cAt_xu (w₀ : FeasTuple n m l N) (t : Fin N) :
    ContinuousAt (fun w : FeasTuple n m l N ↦ (w.x t.castSucc, w.u t)) w₀ := by
  simp_rw [FeasTuple.x_def, FeasTuple.u_def]
  exact ((continuous_apply _).comp continuous_fst).continuousAt.prodMk
    ((continuous_apply _).comp continuous_snd.fst).continuousAt
private lemma cAt_s (w₀ : FeasTuple n m l N) (t : Fin N) :
    ContinuousAt (fun w : FeasTuple n m l N ↦ w.s t) w₀ := by
  simp_rw [FeasTuple.s_def]; exact ((continuous_apply _).comp continuous_snd.snd).continuousAt

private lemma cAt_feasQ_parts (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : FeasTuple n m l N} (hw : P.IsStrictPrimalDualFeasible w₀)
    (has : P.SatisfiesAssumption2Feas μ w₀) (t : Fin N) :
    let Q := fun w ↦ P.feasQ μ w t
    ContinuousAt (fun w ↦ (Q w).Qs) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qsx) w₀ ∧
      ContinuousAt (fun w ↦ (Q w).Qsu) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Quu) w₀ ∧
      ContinuousAt (fun w ↦ (Q w).Qxu) w₀ := by
  have hxu := cAt_xu w₀ t; have hs := cAt_s w₀ t
  have hV := P.continuousAt_feasBackward μ hP hw has t.succ
  have hVx := continuous_fst.continuousAt.comp hV; have hVxx := continuous_snd.continuousAt.comp hV
  have htc {k a b : ℕ} {v : FeasTuple n m l N → Fin k → ℝ} (hv : ContinuousAt v w₀)
      {T : Fin k → (Fin n → ℝ) → (Fin m → ℝ) → Matrix (Fin a) (Fin b) ℝ}
      (hT : ∀ c, Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ T c p.1 p.2)) :
      ContinuousAt (fun w ↦ tensorContract (v w) (fun c ↦ T c (w.x t.castSucc) (w.u t))) w₀ :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
      simp_rw [tensorContract_apply]
      exact tendsto_finsetSum _ fun c _ ↦ ((continuous_apply c).continuousAt.comp hv).mul
        ((continuous_id.matrix_elem i j).continuousAt.comp ((hT c).continuousAt.comp hxu))
  refine ⟨by simp_rw [feasQ_def, stageQModel_Qs_eq]; exact hP.2.1.continuous.continuousAt.comp hxu,
    by simp_rw [feasQ_def, stageQModel_Qsx]
       exact (continuous_jacobianX hP.2.1).continuousAt.comp hxu,
    by simp_rw [feasQ_def, stageQModel_Qsu]
       exact (continuous_jacobianU hP.2.1).continuousAt.comp hxu, ?_, ?_⟩
  · have hfu := (continuous_jacobianU hP.1).continuousAt.comp hxu
    simp_rw [feasQ_def, stageQModel_Quu, P.stageLagrangianUU_eq hP]
    exact (((continuous_partialHessUU hP.2.2.1).continuousAt.comp hxu).add
      (htc hs fun a ↦ continuous_partialHessUU (contDiff_component hP.2.1 a))).add
      ((cAt_mMul (cAt_mMul (cAt_mTrans hfu) hVxx) hfu)) |>.add
      (htc hVx fun a ↦ continuous_partialHessUU (contDiff_component hP.1 a))
  · have hfx := (continuous_jacobianX hP.1).continuousAt.comp hxu
    have hfu := (continuous_jacobianU hP.1).continuousAt.comp hxu
    simp_rw [feasQ_def, stageQModel_Qxu, P.stageLagrangianXU_eq hP]
    exact (((continuous_partialHessXU hP.2.2.1).continuousAt.comp hxu).add
      (htc hs fun a ↦ continuous_partialHessXU (contDiff_component hP.2.1 a))).add
      ((cAt_mMul (cAt_mMul (cAt_mTrans hfx) hVxx) hfu)) |>.add
      (htc hVx fun a ↦ continuous_partialHessXU (contDiff_component hP.1 a))

private lemma cAt_hatQuu (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {wStar : FeasTuple n m l N} (hwS : P.IsStrictPrimalDualFeasible wStar)
    (has : P.SatisfiesAssumption2Feas μ wStar) (t : Fin N) :
    ContinuousAt (fun w ↦ (P.feasHatQ μ w t).hatQuu) wStar := by
  obtain ⟨hQs, _, hQsu, hQuu, _⟩ := cAt_feasQ_parts P μ hP hwS has t
  have hQus : ContinuousAt (fun w ↦ (P.feasQ μ w t).Qus) wStar := by
    simp_rw [StageQModel.Qus_def]; exact cAt_mTrans hQsu
  simp_rw [feasHatQ_def, feasHatQOfQ_def]
  exact hQuu.sub (cAt_mMul (cAt_mMul (cAt_mMul hQus (ContinuousAt.matrix_inv (cAt_diag hQs)
    (isUnit_diagC_of_strictFeas hwS t))) (cAt_diag (cAt_s wStar t))) hQsu)

private abbrev LocalFeasBall (P : OptimalControlProblem n m l N) (μ : ℝ)
    (wStar : FeasTuple n m l N) (εbar B : ℝ) : Prop :=
  ∀ w ∈ Metric.closedBall wStar εbar,
    (∀ t : Fin N, VecLT (P.c (w.x t.castSucc) (w.u t)) 0) ∧ (∀ t : Fin N, VecLT 0 (w.s t)) ∧
    P.SatisfiesAssumption2Feas μ w ∧ (∀ t : Fin (N + 1), (P.feasValueModel μ w t).2.IsSymm) ∧
    (∀ t : Fin (N + 1), ‖(P.feasValueModel μ w t).1‖ ≤ B ∧ ‖(P.feasValueModel μ w t).2‖ ≤ B) ∧
    (∀ t : Fin N, ‖(P.feasQ μ w t).Qxu‖ ≤ B ∧ ‖(P.feasQ μ w t).Qxs‖ ≤ B ∧
      ‖(P.feasCoeffs μ w t).beta‖ ≤ B ∧ ‖(P.feasCoeffs μ w t).theta‖ ≤ B ∧
      ‖P.feasOperator μ w t‖ ≤ B ∧ ‖w.s t‖ ≤ B ∧
      ‖jacobianX P.f (w.x t.castSucc) (w.u t)‖ ≤ B ∧
      ‖jacobianU P.f (w.x t.castSucc) (w.u t)‖ ≤ B)

private lemma exists_local_feas_ball (P : OptimalControlProblem n m l N) {μ : ℝ} (hμ : 0 < μ)
    (hP : P.IsC3) {wStar : FeasTuple n m l N} (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0) (has : P.SatisfiesAssumption2Feas μ wStar) :
    ∃ εbar > 0, εbar ≤ 1 ∧ ∃ B ≥ 0, P.LocalFeasBall μ wStar εbar B := by
  have hwS := P.isStrictPrimalDualFeasible_of_stationarity hμ hwStar hF
  have hc_ev : ∀ t : Fin N, ∀ᶠ w in 𝓝 wStar, VecLT (P.c (w.x t.castSucc) (w.u t)) 0 := fun t ↦ by
    simp_rw [vecLT_iff, eventually_all]; exact fun i ↦ ((continuous_apply i).continuousAt.comp
      (hP.isC2.2.1.continuous.continuousAt.comp (cAt_xu wStar t))).eventually_lt
      continuousAt_const (hwS.1 t i)
  have hs_ev : ∀ t : Fin N, ∀ᶠ w in 𝓝 wStar, VecLT 0 (w.s t) := fun t ↦ by
    simp_rw [vecLT_iff, eventually_all]; exact fun i ↦ continuousAt_const.eventually_lt
      ((continuous_apply i).continuousAt.comp (cAt_s wStar t)) (hwS.2.1 t i)
  have hhat_of : ∀ (t : Fin N), (∀ᶠ w in 𝓝 wStar, (P.feasValueModel μ w t.succ).2.IsSymm) →
      ∀ᶠ w in 𝓝 wStar, (P.feasHatQ μ w t).hatQuu.PosDef := fun t hV ↦
    eventually_posDef_of_symm_of_continuousAt (cAt_hatQuu P μ hP.isC2 hwS has t) (has t)
      (hV.mono fun w hwV ↦ by
        rw [feasHatQ_def]
        exact feasHatQOfQ_hatQuu_isSymm (P.stageQModel_Quu_isSymm hP.isC2 _ _ _ _ hwV) _ _)
  have hsymm_all : ∀ t : Fin (N + 1), ∀ᶠ w in 𝓝 wStar, (P.feasValueModel μ w t).2.IsSymm :=
    fin_backward_induction (N := N) (by
      filter_upwards with w; rw [feasValueModel_last]
      exact hessianMat_isSymm hP.isC2.2.2.2.contDiffAt) fun t hVsucc ↦ by
        filter_upwards [hVsucc, hc_ev t, hhat_of t hVsucc] with w hwV hwc hwH
        rw [feasValueModel_castSucc]
        exact P.feasValueStep_snd_isSymm μ hP.isC2 _ _ _ hwV hwc.isUnit_diagMat_of_neg
          (by simpa only [feasHatQ_def, feasQ_def] using hwH)
  have hev : ∀ᶠ w in 𝓝 wStar,
      (∀ t, VecLT (P.c (w.x t.castSucc) (w.u t)) 0) ∧ (∀ t, VecLT 0 (w.s t)) ∧
      P.SatisfiesAssumption2Feas μ w ∧ (∀ t, (P.feasValueModel μ w t).2.IsSymm) := by
    have hhat : ∀ᶠ w in 𝓝 wStar, P.SatisfiesAssumption2Feas μ w := by
      simp_rw [satisfiesAssumption2Feas_iff, eventually_all]
      exact fun t ↦ hhat_of t (hsymm_all t.succ)
    filter_upwards [eventually_all.2 hc_ev, eventually_all.2 hs_ev, hhat,
      eventually_all.2 hsymm_all] with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  rcases Metric.eventually_nhds_iff_ball.1 hev with ⟨δ₀, hδ₀, hball₀⟩
  let g : (Fin (N + 1) × Fin 2) ⊕ (Fin N × Fin 8) → FeasTuple n m l N → ℝ
    | .inl (t, 0), w => ‖(P.feasValueModel μ w t).1‖
    | .inl (t, 1), w => ‖(P.feasValueModel μ w t).2‖
    | .inr (t, 0), w => ‖(P.feasQ μ w t).Qxu‖ | .inr (t, 1), w => ‖(P.feasQ μ w t).Qxs‖
    | .inr (t, 2), w => ‖(P.feasCoeffs μ w t).beta‖ | .inr (t, 3), w => ‖(P.feasCoeffs μ w t).theta‖
    | .inr (t, 4), w => ‖P.feasOperator μ w t‖ | .inr (t, 5), w => ‖w.s t‖
    | .inr (t, 6), w => ‖jacobianX P.f (w.x t.castSucc) (w.u t)‖
    | .inr (t, 7), w => ‖jacobianU P.f (w.x t.castSucc) (w.u t)‖
  have hg : ∀ p, ContinuousAt (g p) wStar := by
    rintro (⟨t, i⟩ | ⟨t, i⟩)
    · have hV := P.continuousAt_feasBackward μ hP.isC2 hwS has t
      fin_cases i <;> [exact (continuous_fst.continuousAt.comp hV).norm;
        exact cAt_mNorm (continuous_snd.continuousAt.comp hV)]
    · obtain ⟨hQs, hQsx, hQsu, _, hQxu⟩ := cAt_feasQ_parts P μ hP.isC2 hwS has t
      have hQxs : ContinuousAt (fun w ↦ (P.feasQ μ w t).Qxs) wStar := by
        simp_rw [StageQModel.Qxs_def]; exact cAt_mTrans hQsx
      have hS := cAt_diag (cAt_s wStar t)
      have hCinv := ContinuousAt.matrix_inv (cAt_diag hQs) (isUnit_diagC_of_strictFeas hwS t)
      have hHinv := ContinuousAt.matrix_inv (cAt_hatQuu P μ hP.isC2 hwS has t) (has t).isUnit
      have hbeta : ContinuousAt (fun w ↦ (P.feasCoeffs μ w t).beta) wStar := by
        have hhatQux : ContinuousAt (fun w ↦ (P.feasHatQ μ w t).hatQux) wStar := by
          simp_rw [FeasHatQ.hatQux_def, feasHatQ_def, feasHatQOfQ_def]
          exact cAt_mTrans (hQxu.sub (cAt_mMul (cAt_mMul (cAt_mMul hQxs hCinv) hS) hQsu))
        refine (cAt_mMul hHinv.neg hhatQux).congr (hev.mono fun w ⟨hc, _, hasw, _⟩ ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [feasCoeffs_def, feasCoeffsOfQ_beta_eq
          (by rw [feasQ_def, stageQModel_Qs_eq]; exact (hc t).isUnit_diagMat_of_neg)
          (by simpa [feasHatQ_def] using (hasw t).isUnit), ← feasHatQ_def]
      have htheta : ContinuousAt (fun w ↦ (P.feasCoeffs μ w t).theta) wStar := by
        refine (cAt_mMul hCinv.neg ((cAt_mMul hS hQsx).add
          (cAt_mMul (cAt_mMul hS hQsu) hbeta))).congr (hev.mono fun w ⟨hc, _, hasw, _⟩ ↦ ?_)
        dsimp only [Pi.neg_apply, Pi.add_apply]; rw [feasCoeffs_def, feasCoeffsOfQ_theta_eq
          (by rw [feasQ_def, stageQModel_Qs_eq]; exact (hc t).isUnit_diagMat_of_neg)
          (by simpa [feasHatQ_def] using (hasw t).isUnit), ← feasCoeffs_def]
      fin_cases i <;> [exact cAt_mNorm hQxu; exact cAt_mNorm hQxs; exact cAt_mNorm hbeta;
        exact cAt_mNorm htheta;
        exact cAt_mNorm (P.feasible_backward_continuity μ hP.isC2 hwS has t).2;
        exact (cAt_s wStar t).norm;
        exact cAt_mNorm ((continuous_jacobianX hP.isC2.1).continuousAt.comp (cAt_xu wStar t));
        exact cAt_mNorm ((continuous_jacobianU hP.isC2.1).continuousAt.comp (cAt_xu wStar t))]
  obtain ⟨ε₁, hε₁, hε₁1, B, hB0, hB⟩ := exists_closedBall_bound_of_continuousAt_family hg
  refine ⟨min ε₁ (δ₀ / 2), lt_min hε₁ (half_pos hδ₀), (min_le_left _ _).trans hε₁1, B, hB0,
    fun w hw ↦ ?_⟩
  obtain ⟨hc, hs, hasw, hsymm⟩ := hball₀ w
    ((Metric.mem_closedBall.1 hw).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))
  have hle : ∀ p, g p w ≤ B := fun p ↦ (le_abs_self (g p w)).trans
    (hB p w (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hw).trans (min_le_left _ _))))
  exact ⟨hc, hs, hasw, hsymm, fun t ↦ ⟨hle (.inl (t, 0)), hle (.inl (t, 1))⟩, fun t ↦
    ⟨hle (.inr (t, 0)), hle (.inr (t, 1)), hle (.inr (t, 2)), hle (.inr (t, 3)),
      hle (.inr (t, 4)), hle (.inr (t, 5)), hle (.inr (t, 6)), hle (.inr (t, 7))⟩⟩

/-! ### 3. Stage-Wise Quadratic Taylor Bounds and Backward Value Induction -/

private abbrev ValueQuadBound (P : OptimalControlProblem n m l N) (μ : ℝ)
    (wStar : FeasTuple n m l N) (εbar : ℝ) (t : Fin (N + 1)) (C : ℝ) : Prop :=
  ∀ w : FeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u → w ∈ Metric.closedBall wStar εbar →
    ‖(P.feasValueModel μ wStar t).1 - (P.feasValueModel μ w t).1 -
      (P.feasValueModel μ w t).2 *ᵥ (wStar.x t - w.x t)‖ ≤ C * ‖w - wStar‖ ^ 2

private lemma stage_grad_taylor_core {d : ℕ} {gq gqS : Fin d → ℝ}
    {Hqx : Matrix (Fin d) (Fin n) ℝ} {Hqu : Matrix (Fin d) (Fin m) ℝ}
    {Jc JcS : Matrix (Fin l) (Fin d) ℝ} {Tcx Tfx : Matrix (Fin d) (Fin n) ℝ}
    {Tcu Tfu : Matrix (Fin d) (Fin m) ℝ} {Jf JfS : Matrix (Fin n) (Fin d) ℝ}
    {Jfx V2 : Matrix (Fin n) (Fin n) ℝ} {Jfu : Matrix (Fin n) (Fin m) ℝ}
    {s sS ds : Fin l → ℝ} {V1 VS1 r_v dx : Fin n → ℝ} {du : Fin m → ℝ}
    {e B Lq Lc Lf K_v : ℝ} (hB0 : 0 ≤ B) (hLq : 0 ≤ Lq) (hLc : 0 ≤ Lc) (hLf : 0 ≤ Lf)
    (hKv : 0 ≤ K_v) (hdxu : ‖(dx, du)‖ ≤ e) (hds : ‖ds‖ ≤ e) (hBs : ‖s‖ ≤ B)
    (hBV1 : ‖V1‖ ≤ B) (hBJf : ‖Jf‖ ≤ B) (hdV : ‖VS1 - V1‖ ≤ K_v * e) (hrv : ‖r_v‖ ≤ K_v * e ^ 2)
    (hss : sS = s + ds) (hVlin : V2 *ᵥ (Jfx *ᵥ dx + Jfu *ᵥ du) = (VS1 - V1) - r_v)
    (hq : ‖gqS - gq - (Hqx *ᵥ dx + Hqu *ᵥ du)‖ ≤ Lq * ‖(dx, du)‖ ^ 2)
    (hc_l : ‖JcSᵀ *ᵥ ds - Jcᵀ *ᵥ ds‖ ≤ Lc * ‖ds‖ * ‖(dx, du)‖)
    (hc_q : ‖JcSᵀ *ᵥ s - Jcᵀ *ᵥ s - (Tcx *ᵥ dx + Tcu *ᵥ du)‖ ≤ Lc * ‖s‖ * ‖(dx, du)‖ ^ 2)
    (hf_l : ‖JfSᵀ *ᵥ (VS1 - V1) - Jfᵀ *ᵥ (VS1 - V1)‖ ≤ Lf * ‖VS1 - V1‖ * ‖(dx, du)‖)
    (hf_q : ‖JfSᵀ *ᵥ V1 - Jfᵀ *ᵥ V1 - (Tfx *ᵥ dx + Tfu *ᵥ du)‖ ≤ Lf * ‖V1‖ * ‖(dx, du)‖ ^ 2) :
    ‖(gqS + JcSᵀ *ᵥ sS + JfSᵀ *ᵥ VS1) - (gq + Jcᵀ *ᵥ s + Jfᵀ *ᵥ V1) -
      ((Hqx + Tcx + Jfᵀ * V2 * Jfx + Tfx) *ᵥ dx +
        (Hqu + Tcu + Jfᵀ * V2 * Jfu + Tfu) *ᵥ du + Jcᵀ *ᵥ ds)‖ ≤
      (Lq + Lc * B + Lc + Lf * B + Lf * K_v + (n : ℝ) * B * K_v) * e ^ 2 := by
  let r1 := gqS - gq - (Hqx *ᵥ dx + Hqu *ᵥ du)
  let r2 := JcSᵀ *ᵥ s - Jcᵀ *ᵥ s - (Tcx *ᵥ dx + Tcu *ᵥ du); let r3 := JcSᵀ *ᵥ ds - Jcᵀ *ᵥ ds
  let r4 := JfSᵀ *ᵥ V1 - Jfᵀ *ᵥ V1 - (Tfx *ᵥ dx + Tfu *ᵥ du)
  let r5 := JfSᵀ *ᵥ (VS1 - V1) - Jfᵀ *ᵥ (VS1 - V1)
  have hsplit : (gqS + JcSᵀ *ᵥ sS + JfSᵀ *ᵥ VS1) - (gq + Jcᵀ *ᵥ s + Jfᵀ *ᵥ V1) -
      ((Hqx + Tcx + Jfᵀ * V2 * Jfx + Tfx) *ᵥ dx +
        (Hqu + Tcu + Jfᵀ * V2 * Jfu + Tfu) *ᵥ du + Jcᵀ *ᵥ ds) =
      r1 + r2 + r3 + r4 + r5 + Jfᵀ *ᵥ r_v := by
    rw [hss, show JfSᵀ *ᵥ VS1 = JfSᵀ *ᵥ V1 + JfSᵀ *ᵥ (VS1 - V1) from by
        rw [← Matrix.mulVec_add]; congr 1; abel, Matrix.mulVec_add,
      show (Hqx + Tcx + Jfᵀ * V2 * Jfx + Tfx) *ᵥ dx +
        (Hqu + Tcu + Jfᵀ * V2 * Jfu + Tfu) *ᵥ du = (Hqx + Tcx + Tfx) *ᵥ dx +
        (Hqu + Tcu + Tfu) *ᵥ du + Jfᵀ *ᵥ (V2 *ᵥ (Jfx *ᵥ dx + Jfu *ᵥ du)) from by
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]; abel,
      hVlin, Matrix.mulVec_sub Jfᵀ (VS1 - V1) r_v]
    simp only [r1, r2, r3, r4, r5, Matrix.add_mulVec]; abel
  rw [hsplit]
  have he : 0 ≤ e := (norm_nonneg _).trans hdxu
  have hsq : ‖(dx, du)‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdxu 2
  have hr3 : ‖r3‖ ≤ Lc * e ^ 2 := hc_l.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hds hLc)
    hdxu (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hr5 : ‖r5‖ ≤ Lf * K_v * e ^ 2 := hf_l.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hdV hLf)
    hdxu (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hr6 : ‖Jfᵀ *ᵥ r_v‖ ≤ (n : ℝ) * B * K_v * e ^ 2 := (norm_mulVec_le _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (Matrix.norm_transpose Jf ▸ hBJf)
      (Nat.cast_nonneg _)) hrv (norm_nonneg _) (by positivity)).trans_eq (by ring))
  refine (by grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le] :
    ‖r1 + r2 + r3 + r4 + r5 + Jfᵀ *ᵥ r_v‖ ≤
      ‖r1‖ + ‖r2‖ + ‖r3‖ + ‖r4‖ + ‖r5‖ + ‖Jfᵀ *ᵥ r_v‖).trans ?_
  linarith [hq.trans (mul_le_mul_of_nonneg_left hsq hLq),
    hc_q.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBs hLc) hsq (sq_nonneg _) (by positivity)),
    hf_q.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBV1 hLf) hsq (sq_nonneg _) (by positivity))]

private lemma stage_coeff_step_bounds (P : OptimalControlProblem n m l N) {μ : ℝ} (hP : P.IsC3)
    {wStar : FeasTuple n m l N} (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0)
    {εbar B : ℝ} (hε0 : 0 < εbar) (hε1 : εbar ≤ 1) (hB0 : 0 ≤ B)
    (hball : P.LocalFeasBall μ wStar εbar B) (t : Fin N) {Cnext : ℝ} (hCnext0 : 0 ≤ Cnext)
    (hIH : P.ValueQuadBound μ wStar εbar t.succ Cnext) :
    ∃ K_res ≥ 0, ∃ C_t ≥ 0,
      ∀ w : FeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u →
        w ∈ Metric.closedBall wStar εbar →
        let dx := wStar.x t.castSucc - w.x t.castSucc; let C := P.feasCoeffs μ w t
        ‖(wStar.u t - w.u t) - (C.alpha + C.beta *ᵥ dx)‖ ≤ K_res * ‖w - wStar‖ ^ 2 ∧
        ‖(wStar.s t - w.s t) - (C.eta + C.theta *ᵥ dx)‖ ≤ K_res * ‖w - wStar‖ ^ 2 ∧
        ‖(P.feasValueModel μ wStar t.castSucc).1 - (P.feasValueModel μ w t.castSucc).1 -
          (P.feasValueModel μ w t.castSucc).2 *ᵥ dx‖ ≤ C_t * ‖w - wStar‖ ^ 2 := by
  let p₀ := (wStar.x t.castSucc, wStar.u t)
  have hp₀ : p₀ ∈ Metric.closedBall p₀ εbar := Metric.mem_closedBall_self hε0.le
  obtain ⟨Lqx, hLqx0, hLqx⟩ := partialGradX_quad_taylor_bound hP.2.2.1 p₀ εbar
  obtain ⟨Lqu, hLqu0, hLqu⟩ := partialGradU_quad_taylor_bound hP.2.2.1 p₀ εbar
  obtain ⟨Lcx, hLcx0, hLcx⟩ := jacobianX_transpose_mulVec_fixed_quad_taylor_bound hP.2.1 p₀ εbar
  obtain ⟨Lcu, hLcu0, hLcu⟩ := jacobianU_transpose_mulVec_fixed_quad_taylor_bound hP.2.1 p₀ εbar
  obtain ⟨Lfx, hLfx0, hLfx⟩ := jacobianX_transpose_mulVec_fixed_quad_taylor_bound hP.1 p₀ εbar
  obtain ⟨Lfu, hLfu0, hLfu⟩ := jacobianU_transpose_mulVec_fixed_quad_taylor_bound hP.1 p₀ εbar
  obtain ⟨Lc, hLc0, hLc⟩ := vec_quad_taylor_bound hP.isC2.2.1 p₀ εbar
  obtain ⟨Lf, hLf0, hLf⟩ := vec_quad_taylor_bound hP.isC2.1 p₀ εbar
  let K_v := (n : ℝ) * B * Lf + Cnext
  let C_qx := Lqx + Lcx * B + Lcx + Lfx * B + Lfx * K_v + (n : ℝ) * B * K_v
  let C_qu := Lqu + Lcu * B + Lcu + Lfu * B + Lfu * K_v + (n : ℝ) * B * K_v
  let C_r := B * Lc + Lc
  let K_res : ℝ := ((m + l : ℕ) : ℝ) * B * max C_qu C_r
  let C_t : ℝ := C_qx + ((m : ℝ) * B * K_res + (l : ℝ) * B * K_res)
  refine ⟨K_res, by positivity, C_t, by positivity, fun w hdyn hw ↦ ?_⟩
  let x := w.x t.castSucc; let u := w.u t; let s := w.s t
  let xS := wStar.x t.castSucc; let uS := wStar.u t; let sS := wStar.s t
  let dx := xS - x; let du := uS - u; let ds := sS - s; let dx' := wStar.x t.succ - w.x t.succ
  let V := P.feasValueModel μ w t.succ; let VS := P.feasValueModel μ wStar t.succ
  obtain ⟨hc, hs, hasw, hsymm, hBV, hBt⟩ := hball w hw
  obtain ⟨hBQxu, hBQxs, _, _, hBP, hBs, hBfx, hBfu⟩ := hBt t
  have hxu := mem_closedBall_xu hw t; have hdxu := norm_xu_sub_le w wStar t
  have hds : ‖ds‖ ≤ ‖w - wStar‖ := by rw [norm_sub_rev]; exact norm_s_sub_le w wStar t
  have hdxu_sq : ‖(dx, du)‖ ^ 2 ≤ ‖w - wStar‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdxu 2
  have hw1 : ‖w - wStar‖ ≤ 1 := (Metric.mem_closedBall.1 hw).trans hε1
  have hdx'_eq : dx' = P.f xS uS - P.f x u := by
    dsimp [dx', xS, uS, x, u]; rw [hwStar.2.2 t, hdyn t]
  obtain ⟨hf_lip, hf_tay⟩ := hLf x xS u uS hxu hp₀; rw [← hdx'_eq] at hf_lip hf_tay
  let e_f := dx' - (jacobianX P.f x u *ᵥ dx + jacobianU P.f x u *ᵥ du)
  let e_V := VS.1 - V.1 - V.2 *ᵥ dx'; let r_v := V.2 *ᵥ e_f + e_V
  have hV_norm : ‖VS.1 - V.1‖ ≤ K_v * ‖w - wStar‖ := by
    rw [show VS.1 - V.1 = V.2 *ᵥ dx' + e_V from by dsimp [e_V]; abel]
    have hsq1 : ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖ := by nlinarith [norm_nonneg (w - wStar)]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_mulVec_le V.2 dx').trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hBV t.succ).2 (Nat.cast_nonneg _)) (hf_lip.trans
        (mul_le_mul_of_nonneg_left hdxu hLf0)) (norm_nonneg _) (by positivity))) ((hIH w hdyn
      hw).trans (mul_le_mul_of_nonneg_left hsq1 hCnext0))).trans_eq (by dsimp [K_v]; ring))
  have hr_v_norm : ‖r_v‖ ≤ K_v * ‖w - wStar‖ ^ 2 :=
    (norm_add_le _ _).trans ((add_le_add ((norm_mulVec_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hBV t.succ).2 (Nat.cast_nonneg _)) (hf_tay.trans
        (mul_le_mul_of_nonneg_left hdxu_sq hLf0)) (norm_nonneg _) (by positivity)))
      (hIH w hdyn hw)).trans_eq (by dsimp [K_v]; ring))
  have hVlin : V.2 *ᵥ (jacobianX P.f x u *ᵥ dx + jacobianU P.f x u *ᵥ du) = (VS.1 - V.1) - r_v :=
    by dsimp only [r_v, e_V, e_f]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
  have hq1 := hP.isC2.2.2.1.differentiable (by norm_num)
  have hc1 := hP.isC2.2.1.differentiable (by norm_num)
  have hStat := (P.feasStationarityMap_eq_zero_iff μ wStar).1 hF
  let Q := P.feasQ μ w t; let C := P.feasCoeffs μ w t; let r := P.compResidual μ x u s
  have hCqx : ‖(P.feasQ μ wStar t).Qx - Q.Qx - (Q.Qxx *ᵥ dx + Q.Qxu *ᵥ du + Q.Qxs *ᵥ ds)‖ ≤
      C_qx * ‖w - wStar‖ ^ 2 := by
    rw [show Q = P.feasQ μ w t from rfl, feasQ_def, feasQ_def, stageQModel_Qx_eq,
      stageQModel_Qx_eq, stageQModel_Qxx, stageQModel_Qxu, StageQModel.Qxs_def, stageQModel_Qsx,
      P.stageLagrangianX_eq sS (hq1 _) (hc1 _), P.stageLagrangianX_eq s (hq1 _) (hc1 _),
      P.stageLagrangianXX_eq hP.isC2, P.stageLagrangianXU_eq hP.isC2]
    exact stage_grad_taylor_core (sS := sS) (ds := ds) hB0 hLqx0 hLcx0 hLfx0 (by positivity) hdxu
      hds hBs (hBV t.succ).1 hBfx hV_norm hr_v_norm (by dsimp [ds]; abel) hVlin
      (hLqx x xS u uS hxu hp₀).2 (hLcx ds x xS u uS hxu hp₀).1 (hLcx s x xS u uS hxu hp₀).2
      (hLfx (VS.1 - V.1) x xS u uS hxu hp₀).1 (hLfx V.1 x xS u uS hxu hp₀).2
  have hCqu : ‖Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds‖ ≤ C_qu * ‖w - wStar‖ ^ 2 := by
    rw [show Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds = -((P.feasQ μ wStar t).Qu - Q.Qu -
        (Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds)) from by rw [hStat.1 t]; abel, norm_neg,
      show Q = P.feasQ μ w t from rfl, feasQ_def, feasQ_def, stageQModel_Qu_eq,
      stageQModel_Qu_eq, StageQModel.Qux_def, stageQModel_Qxu, stageQModel_Quu, StageQModel.Qus_def,
      stageQModel_Qsu, P.stageLagrangianU_eq sS (hq1 _) (hc1 _),
      P.stageLagrangianU_eq s (hq1 _) (hc1 _), P.stageLagrangianXU_eq hP.isC2,
      P.stageLagrangianUU_eq hP.isC2, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_add, ← partialHessUX_def, tensorContract_transpose, tensorContract_transpose,
      ← tensorUX_def P.c, ← tensorUX_def P.f, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hsymm t.succ).eq, ← Matrix.mul_assoc]
    exact stage_grad_taylor_core (sS := sS) (ds := ds) hB0 hLqu0 hLcu0 hLfu0 (by positivity) hdxu
      hds hBs (hBV t.succ).1 hBfu hV_norm hr_v_norm (by dsimp [ds]; abel) hVlin
      (hLqu x xS u uS hxu hp₀).2 (hLcu ds x xS u uS hxu hp₀).1 (hLcu s x xS u uS hxu hp₀).2
      (hLfu (VS.1 - V.1) x xS u uS hxu hp₀).1 (hLfu V.1 x xS u uS hxu hp₀).2
  have hCr : ‖r + (diagMat s * Q.Qsx) *ᵥ dx + (diagMat s * Q.Qsu) *ᵥ du +
      diagMat Q.Qs *ᵥ ds‖ ≤ C_r * ‖w - wStar‖ ^ 2 := by
    obtain ⟨hc_lip, hc_tay⟩ := hLc x xS u uS hxu hp₀
    let e_c := P.c xS uS - P.c x u - (jacobianX P.c x u *ᵥ dx + jacobianU P.c x u *ᵥ du)
    have hr_eq : r + (diagMat s * Q.Qsx) *ᵥ dx + (diagMat s * Q.Qsu) *ᵥ du + diagMat Q.Qs *ᵥ ds =
        -(diagMat s *ᵥ e_c + diagMat (P.c xS uS - P.c x u) *ᵥ ds) := by
      have hsub : P.compResidual μ xS uS sS - r = diagMat s *ᵥ (P.c xS uS - P.c x u) +
          diagMat (P.c x u) *ᵥ ds + diagMat (P.c xS uS - P.c x u) *ᵥ ds := by
        ext i; simp only [r, compResidual_apply, diagMat_mulVec, hadamardProd_apply, Pi.sub_apply,
          Pi.add_apply]; dsimp [ds]; ring
      rw [show Q = P.feasQ μ w t from rfl, feasQ_def, stageQModel_Qs_eq, stageQModel_Qsx,
        stageQModel_Qsu, show r + (diagMat s * jacobianX P.c x u) *ᵥ dx + (diagMat s *
        jacobianU P.c x u) *ᵥ du + diagMat (P.c x u) *ᵥ ds = -(P.compResidual μ xS uS sS - r -
        ((diagMat s * jacobianX P.c x u) *ᵥ dx + (diagMat s * jacobianU P.c x u) *ᵥ du +
        diagMat (P.c x u) *ᵥ ds)) from by rw [hStat.2 t]; abel, hsub]
      congr 1; rw [show P.c xS uS - P.c x u = jacobianX P.c x u *ᵥ dx + jacobianU P.c x u *ᵥ du +
        e_c from by dsimp [e_c]; abel, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel
    rw [hr_eq, norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add (norm_diagMat_mulVec_le _ _)
      (norm_diagMat_mulVec_le _ _)).trans ((add_le_add (mul_le_mul hBs (hc_tay.trans
        (mul_le_mul_of_nonneg_left hdxu_sq hLc0)) (norm_nonneg _) hB0) (mul_le_mul (hc_lip.trans
        (mul_le_mul_of_nonneg_left hdxu hLc0)) hds (norm_nonneg _) (by positivity))).trans_eq
        (by dsimp [C_r]; ring)))
  let uHat := C.alpha + C.beta *ᵥ dx; let sHat := C.eta + C.theta *ᵥ dx
  have hunitC : IsUnit (diagMat Q.Qs) := by
    rw [show Q = P.feasQ μ w t from rfl, feasQ_def, stageQModel_Qs_eq]
    exact (hc t).isUnit_diagMat_of_neg
  have hunitS := isUnit_feasSystemMatrix_of_schur hunitC (by
    simpa only [feasHatQ_def] using (hasw t).isUnit)
  have hsys := feasSystemMatrix_mulVec_coeffs (Q := Q) (s := s) (r := r) hunitS dx
  dsimp only at hsys; rw [← feasCoeffs_def] at hsys
  let rhs : Fin m ⊕ Fin l → ℝ := Sum.elim (Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds)
    (r + (diagMat s * Q.Qsx) *ᵥ dx + (diagMat s * Q.Qsu) *ᵥ du + diagMat Q.Qs *ᵥ ds)
  have hsol : Sum.elim (du - uHat) (ds - sHat) = P.feasOperator μ w t *ᵥ rhs := by
    have hdiff_sys : feasSystemMatrix Q s *ᵥ Sum.elim (du - uHat) (ds - sHat) = rhs := by
      rw [show Sum.elim (du - uHat) (ds - sHat) = Sum.elim du ds - Sum.elim uHat sHat from by
          ext (_ | _) <;> rfl, Matrix.mulVec_sub, hsys, feasSystemMatrix_def,
        fromBlocks_mulVec_sum_elim]
      ext (_ | _) <;> simp only [rhs, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply] <;> ring
    rw [← hdiff_sys, feasOperator_def, feasInvOperator_def, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunitS), Matrix.one_mulVec]
  have hsol_norm : ‖Sum.elim (du - uHat) (ds - sHat)‖ ≤ K_res * ‖w - wStar‖ ^ 2 := by
    rw [hsol]; refine (norm_mulVec_le_card _ _).trans ?_
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hBP (Nat.cast_nonneg _))
      ((norm_sum_elim_le _ _).trans (max_le (hCqu.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))) (hCr.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (sq_nonneg _))))) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp [K_res]; ring)
  have hdu := (norm_sum_left_le (Sum.elim (du - uHat) (ds - sHat))).trans hsol_norm
  have hds' := (norm_sum_right_le (Sum.elim (du - uHat) (ds - sHat))).trans hsol_norm
  refine ⟨hdu, hds', ?_⟩
  rw [show (P.feasValueModel μ wStar t.castSucc).1 - (P.feasValueModel μ w t.castSucc).1 -
      (P.feasValueModel μ w t.castSucc).2 *ᵥ dx = ((P.feasQ μ wStar t).Qx - Q.Qx -
        (Q.Qxx *ᵥ dx + Q.Qxu *ᵥ du + Q.Qxs *ᵥ ds)) +
        (Q.Qxu *ᵥ (du - uHat) + Q.Qxs *ᵥ (ds - sHat)) from by
    rw [P.feasValueModel_fst_eq_Qx_of_stationarity hF t, P.feasValueModel_fst_eq_Q_coeffs
      ⟨hc, hs, hdyn⟩ hasw t, P.feasValueModel_snd_eq_Q_coeffs ⟨hc, hs, hdyn⟩ hasw t]
    simp only [Q, C, uHat, sHat, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]; abel]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ((add_le_add hCqx
    (add_le_add ((norm_mulVec_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hBQxu
      (Nat.cast_nonneg _)) hdu (norm_nonneg _) (by positivity))) ((norm_mulVec_le _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hBQxs (Nat.cast_nonneg _)) hds' (norm_nonneg _)
        (by positivity))))).trans_eq (by dsimp [C_t]; ring))

private lemma feas_backward_quad_bounds (P : OptimalControlProblem n m l N) {μ : ℝ} (hP : P.IsC3)
    {wStar : FeasTuple n m l N} (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0)
    {εbar B : ℝ} (hε0 : 0 < εbar) (hε1 : εbar ≤ 1) (hB0 : 0 ≤ B)
    (hball : P.LocalFeasBall μ wStar εbar B) :
    ∃ K_res ≥ 0, ∀ t : Fin N, ∀ w : FeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u →
      w ∈ Metric.closedBall wStar εbar →
      let dx := wStar.x t.castSucc - w.x t.castSucc; let C := P.feasCoeffs μ w t
      ‖(wStar.u t - w.u t) - (C.alpha + C.beta *ᵥ dx)‖ ≤ K_res * ‖w - wStar‖ ^ 2 ∧
      ‖(wStar.s t - w.s t) - (C.eta + C.theta *ᵥ dx)‖ ≤ K_res * ‖w - wStar‖ ^ 2 := by
  classical
  have hV_all : ∀ t : Fin (N + 1), ∃ C_t ≥ 0, P.ValueQuadBound μ wStar εbar t C_t := by
    refine fin_backward_induction (N := N) ?_ fun t ⟨Cnext, hCnext0, hIH⟩ ↦ ?_
    · obtain ⟨Lp, hLp0, hLp⟩ := gradVec_quad_taylor_bound hP.2.2.2 (wStar.x (Fin.last N)) εbar
      refine ⟨Lp, hLp0, fun w _ hw ↦ ?_⟩
      rw [feasValueModel_last, feasValueModel_last]
      have hx := norm_x_sub_le w wStar (Fin.last N)
      exact (hLp _ _ (Metric.mem_closedBall.2 (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [dist_eq_norm]; exact hx.trans hw))
        (Metric.mem_closedBall_self hε0.le)).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact hx) 2) hLp0)
    · obtain ⟨_, _, C_t, hCt0, ht⟩ := P.stage_coeff_step_bounds hP hwStar hF hε0 hε1 hB0 hball
        t hCnext0 hIH
      exact ⟨C_t, hCt0, fun w hdyn hw ↦ (ht w hdyn hw).2.2⟩
  choose C_v hCv0 hCv using hV_all
  choose K_t hKt0 C_t' hCt0' hKt using fun t : Fin N ↦
    P.stage_coeff_step_bounds hP hwStar hF hε0 hε1 hB0 hball t (hCv0 t.succ) (hCv t.succ)
  refine ⟨∑ t : Fin N, K_t t, Finset.sum_nonneg fun t _ ↦ hKt0 t, fun t w hdyn hw ↦ ?_⟩
  have hle := Finset.single_le_sum (fun s _ ↦ hKt0 s) (Finset.mem_univ t)
  exact ⟨(hKt t w hdyn hw).1.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
    (hKt t w hdyn hw).2.1.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

/-! ### 4. Forward-Pass Quadratic Convergence and Corollaries -/

private lemma forward_affine_bound {d : ℕ} {x xS xP : Fin n → ℝ} {z zS zP a : Fin d → ℝ}
    {M : Matrix (Fin d) (Fin n) ℝ} {K_res B K_t e : ℝ} (hB : 0 ≤ B)
    (hzP : zP = z + a + M *ᵥ (xP - x)) (hres : ‖(zS - z) - (a + M *ᵥ (xS - x))‖ ≤ K_res * e)
    (hM : ‖M‖ ≤ B) (hx : ‖xS - xP‖ ≤ K_t * e) :
    ‖zS - zP‖ ≤ (K_res + (n : ℝ) * B * K_t) * e := by
  rw [show zS - zP = ((zS - z) - (a + M *ᵥ (xS - x))) + M *ᵥ (xS - xP) from by
    rw [hzP, show xP - x = (xS - x) - (xS - xP) from by abel, Matrix.mulVec_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hres ((norm_mulVec_le M _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) hx (norm_nonneg _)
    (by positivity)))).trans_eq (by ring))

private lemma feas_forward_state_quad_bounds (P : OptimalControlProblem n m l N) {μ : ℝ}
    (hP : P.IsC3) {wStar : FeasTuple n m l N} (hwStar : P.IsPrimalDualFeasible wStar)
    {εbar B K_res : ℝ} (hε0 : 0 < εbar) (hε1 : εbar ≤ 1) (hB0 : 0 ≤ B)
    (hball : P.LocalFeasBall μ wStar εbar B)
    (hres : ∀ t : Fin N, ∀ w : FeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u →
      w ∈ Metric.closedBall wStar εbar →
      let dx := wStar.x t.castSucc - w.x t.castSucc; let C := P.feasCoeffs μ w t
      ‖(wStar.u t - w.u t) - (C.alpha + C.beta *ᵥ dx)‖ ≤ K_res * ‖w - wStar‖ ^ 2) :
    ∀ t : Fin (N + 1), ∃ ε_t > 0, ε_t ≤ εbar ∧ ∃ K_t ≥ 0,
      ∀ w : FeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u → w.x 0 = wStar.x 0 →
        ‖w - wStar‖ ≤ ε_t → ‖wStar.x t - (P.feasForwardPass μ w).x t‖ ≤ K_t * ‖w - wStar‖ ^ 2 := by
  refine fin_forward_induction (N := N) ?_ fun t ⟨ε_t, hεt0, hεtbar, K_t, hKt0, hIH⟩ ↦ ?_
  · refine ⟨εbar, hε0, le_rfl, 0, le_rfl, fun w _ hx0 _ ↦ ?_⟩
    rw [(P.feasForwardPass_eq μ w).1, hx0, sub_self, norm_zero, zero_mul]
  · let p₀ := (wStar.x t.castSucc, wStar.u t)
    obtain ⟨Lf, hLf0, hLf⟩ := vec_quad_taylor_bound hP.isC2.1 p₀ 1
    let M_xu : ℝ := max K_t (K_res + (n : ℝ) * B * K_t)
    refine ⟨min ε_t (1 / (M_xu + 1)), lt_min hεt0 (by positivity), (min_le_left _ _).trans hεtbar,
      Lf * M_xu, by positivity, fun w hdyn hx0 hnorm ↦ ?_⟩
    have hw_ball : w ∈ Metric.closedBall wStar εbar :=
      Metric.mem_closedBall.2 (hnorm.trans ((min_le_left _ _).trans hεtbar))
    have hnorm_1 : ‖w - wStar‖ ≤ 1 := hnorm.trans ((min_le_left _ _).trans (hεtbar.trans hε1))
    let wPlus := P.feasForwardPass μ w; have hfp := P.feasForwardPass_eq μ w
    have hx_bound := hIH w hdyn hx0 (hnorm.trans (min_le_left _ _))
    have hu_bound : ‖wStar.u t - wPlus.u t‖ ≤ (K_res + (n : ℝ) * B * K_t) * ‖w - wStar‖ ^ 2 :=
      forward_affine_bound hB0 (by rw [hfp.2.1 t, feasControlPolicy_def, one_smul])
        (hres t w hdyn hw_ball) ((hball w hw_ball).2.2.2.2.2 t).2.2.1 hx_bound
    have hxu_bound : ‖(wStar.x t.castSucc - wPlus.x t.castSucc, wStar.u t - wPlus.u t)‖ ≤
        M_xu * ‖w - wStar‖ ^ 2 := by
      rw [Prod.norm_def]; exact max_le
        (hx_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        (hu_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    have hp_mem : (wPlus.x t.castSucc, wPlus.u t) ∈ Metric.closedBall p₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      refine hxu_bound.trans ((mul_le_mul_of_nonneg_left ((by nlinarith [norm_nonneg (w - wStar)] :
        ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖).trans (hnorm.trans (min_le_right _ _)))
        (le_trans hKt0 (le_max_left _ _))).trans ?_)
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    rw [show wStar.x t.succ - wPlus.x t.succ = -(P.f (wPlus.x t.castSucc) (wPlus.u t) -
        P.f (wStar.x t.castSucc) (wStar.u t)) from by rw [hwStar.2.2 t, hfp.2.2.2 t]; abel,
      norm_neg]
    refine ((hLf _ _ _ _ (Metric.mem_closedBall_self zero_le_one) hp_mem).1).trans ?_
    rw [show (wPlus.x t.castSucc - wStar.x t.castSucc, wPlus.u t - wStar.u t) =
      -((wStar.x t.castSucc - wPlus.x t.castSucc, wStar.u t - wPlus.u t)) from by ext <;> simp,
      norm_neg]; exact (mul_le_mul_of_nonneg_left hxu_bound hLf0).trans_eq (by ring)

/-- **Theorem 2**: Under $C^3$ regularity, $\mu > 0$, primal-dual feasibility
and stationarity $F(w^\star, \mu) = 0$, and Assumption 2 at $w^\star$, there exist
$M \ge 0$ and $\varepsilon > 0$ such that every dynamically feasible $w$ with $x_0 = x_0^\star$ and
$\|w - w^\star\| \le \varepsilon$ produces a strictly primal-dual feasible undamped forward iterate
$w^+ = \mathrm{feasForwardPass}(P, \mu, w)$ satisfying $\|w^+ - w^\star\| \le M \|w - w^\star\|^2$
and $\|w^+ - w^\star\| < \|w - w^\star\|$ whenever $w \ne w^\star$. -/
theorem feasible_local_quadratic_convergence (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : FeasTuple n m l N}
    (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Feas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : FeasTuple n m l N,
      P.IsDynamicallyFeasible w.x w.u →
      w.x 0 = wStar.x 0 →
      ‖w - wStar‖ ≤ ε →
      let wPlus := P.feasForwardPass μ w
      P.IsStrictPrimalDualFeasible wPlus ∧
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
        (w ≠ wStar → ‖wPlus - wStar‖ < ‖w - wStar‖) := by
  classical
  obtain ⟨εbar, hε0, hε1, B, hB0, hball⟩ := P.exists_local_feas_ball hμ hP hwStar hF has
  obtain ⟨K_res, _, hres⟩ := P.feas_backward_quad_bounds hP hwStar hF hε0 hε1 hB0 hball
  choose ε_x hεx0 hεxbar K_x hKx0 hKx using P.feas_forward_state_quad_bounds hP hwStar hε0 hε1
    hB0 hball (fun t w hdyn hw ↦ (hres t w hdyn hw).1)
  let ε_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_x
  have hεmin_bar : ε_min ≤ εbar := (Finset.inf'_le ε_x (Finset.mem_univ 0)).trans (hεxbar 0)
  let K_state : ℝ := ∑ t : Fin (N + 1), K_x t
  let M : ℝ := max K_state (K_res + (n : ℝ) * B * K_state)
  have hM0 : 0 ≤ M := le_max_of_le_left (Finset.sum_nonneg fun t _ ↦ hKx0 t)
  refine ⟨M, hM0, min ε_min (min (εbar / (M + 1)) (1 / (M + 1))), lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun t _ ↦ hεx0 t) (lt_min (by positivity)
    (by positivity)), fun w hdyn hx0 hnorm ↦ ?_⟩
  intro wPlus
  have hw_ball : w ∈ Metric.closedBall wStar εbar :=
    Metric.mem_closedBall.2 (hnorm.trans ((min_le_left _ _).trans hεmin_bar))
  have hx_quad : ∀ t : Fin (N + 1), ‖wPlus.x t - wStar.x t‖ ≤ K_state * ‖w - wStar‖ ^ 2 :=
    fun t ↦ by
      rw [norm_sub_rev]
      exact (hKx t w hdyn hx0 (hnorm.trans ((min_le_left _ _).trans
        (Finset.inf'_le ε_x (Finset.mem_univ t))))).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun s _ ↦ hKx0 s) (Finset.mem_univ t)) (sq_nonneg _))
  have hfp := P.feasForwardPass_eq μ w
  have hu_quad : ∀ t : Fin N, ‖wPlus.u t - wStar.u t‖ ≤ M * ‖w - wStar‖ ^ 2 := fun t ↦ by
    rw [norm_sub_rev]; exact (forward_affine_bound hB0 (by rw [hfp.2.1 t, feasControlPolicy_def,
      one_smul]) (hres t w hdyn hw_ball).1 ((hball w hw_ball).2.2.2.2.2 t).2.2.1 (by
      rw [norm_sub_rev]; exact hx_quad t.castSucc)).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))
  have hs_quad : ∀ t : Fin N, ‖wPlus.s t - wStar.s t‖ ≤ M * ‖w - wStar‖ ^ 2 := fun t ↦ by
    rw [norm_sub_rev]; exact (forward_affine_bound hB0 (by rw [hfp.2.2.1 t, feasDualPolicy_def,
      one_smul]) (hres t w hdyn hw_ball).2 ((hball w hw_ball).2.2.2.2.2 t).2.2.2.1 (by
      rw [norm_sub_rev]; exact hx_quad t.castSucc)).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))
  have hwPlus_quad : ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := by
    rw [show wPlus - wStar = (wPlus.x - wStar.x, wPlus.u - wStar.u, wPlus.s - wStar.s)
      from by rw [FeasTuple.x_def, FeasTuple.u_def, FeasTuple.s_def]; rfl]
    refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun t ↦ (hx_quad t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) (max_le
      (pi_norm_le_iff_of_nonneg (by positivity) |>.2 hu_quad)
      (pi_norm_le_iff_of_nonneg (by positivity) |>.2 hs_quad))
  have hw_le1 : ‖w - wStar‖ ≤ 1 := hnorm.trans ((min_le_left _ _).trans (hεmin_bar.trans hε1))
  have hwPlus_ball : wPlus ∈ Metric.closedBall wStar εbar := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine hwPlus_quad.trans ((mul_le_mul_of_nonneg_left ((by nlinarith [norm_nonneg (w - wStar)] :
      ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖).trans (hnorm.trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hM0).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith))
  refine ⟨⟨(hball wPlus hwPlus_ball).1, (hball wPlus hwPlus_ball).2.1, hfp.2.2.2⟩,
    hwPlus_quad, fun hne ↦ ?_⟩
  exact (hwPlus_quad.trans_eq (by ring : M * ‖w - wStar‖ ^ 2 = (M * ‖w - wStar‖) *
    ‖w - wStar‖)).trans_lt ((mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left (hnorm.trans
    ((min_le_right _ _).trans (min_le_right _ _))) hM0).trans_lt
    (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)) (norm_sub_pos_iff.2 hne)).trans_eq
    (one_mul _))

/-- Strict primal-dual feasible version of `feasible_local_quadratic_convergence`. -/
theorem feasible_local_quadratic_convergence_of_strict (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : FeasTuple n m l N}
    (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Feas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : FeasTuple n m l N,
      P.IsStrictPrimalDualFeasible w →
      w.x 0 = wStar.x 0 →
      ‖w - wStar‖ ≤ ε →
      let wPlus := P.feasForwardPass μ w
      P.IsStrictPrimalDualFeasible wPlus ∧
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
        (w ≠ wStar → ‖wPlus - wStar‖ < ‖w - wStar‖) := by
  obtain ⟨M, hM, ε, hε, hconv⟩ := P.feasible_local_quadratic_convergence hμ hP hwStar hF has
  exact ⟨M, hM, ε, hε, fun w hw ↦ hconv w hw.2.2⟩

/-- Euclidean $L^2$-norm corollary of `feasible_local_quadratic_convergence` via
`feasToEuclidean n m l N`, matching Theorem 2. -/
theorem feasible_local_quadratic_convergence_l2 (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : FeasTuple n m l N}
    (hwStar : P.IsPrimalDualFeasible wStar)
    (hF : P.feasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Feas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : FeasTuple n m l N,
      P.IsDynamicallyFeasible w.x w.u →
      w.x 0 = wStar.x 0 →
      ‖feasToEuclidean n m l N w - feasToEuclidean n m l N wStar‖ ≤ ε →
      let wPlus := P.feasForwardPass μ w
      P.IsStrictPrimalDualFeasible wPlus ∧
        ‖feasToEuclidean n m l N wPlus - feasToEuclidean n m l N wStar‖ ≤
          M * ‖feasToEuclidean n m l N w - feasToEuclidean n m l N wStar‖ ^ 2 ∧
        (w ≠ wStar →
          ‖feasToEuclidean n m l N wPlus - feasToEuclidean n m l N wStar‖ <
            ‖feasToEuclidean n m l N w - feasToEuclidean n m l N wStar‖) := by
  let φ := feasToEuclidean n m l N
  obtain ⟨M₀, hM₀, ε₀, hε₀, hconv⟩ := P.feasible_local_quadratic_convergence hμ hP hwStar hF has
  let C : ℝ := Real.sqrt (((N + 1) * n + N * m + N * l : ℕ) : ℝ)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _; let M : ℝ := C * M₀
  refine ⟨M, mul_nonneg hC0 hM₀, min ε₀ (1 / (M + 1)), lt_min hε₀ (by positivity),
    fun w hdyn hx0 hnorm ↦ ?_⟩
  have hsup_le : ‖w - wStar‖ ≤ ‖φ w - φ wStar‖ :=
    map_sub φ w wStar ▸ norm_le_norm_feasToEuclidean (w - wStar)
  obtain ⟨hstrict, hquad, _⟩ := hconv w hdyn hx0 (hsup_le.trans (hnorm.trans (min_le_left _ _)))
  have hl2_quad : ‖φ (P.feasForwardPass μ w) - φ wStar‖ ≤ M * ‖φ w - φ wStar‖ ^ 2 := by
    rw [← map_sub]; refine (norm_feasToEuclidean_le _).trans ((mul_le_mul_of_nonneg_left hquad
      hC0).trans ((by gcongr : C * (M₀ * ‖w - wStar‖ ^ 2) ≤
        C * (M₀ * ‖φ w - φ wStar‖ ^ 2)).trans_eq (by dsimp [M]; ring)))
  refine ⟨hstrict, hl2_quad, fun hne ↦ (hl2_quad.trans_eq (by ring : M * ‖φ w - φ wStar‖ ^ 2 =
    (M * ‖φ w - φ wStar‖) * ‖φ w - φ wStar‖)).trans_lt ((mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left (hnorm.trans (min_le_right _ _)) (mul_nonneg hC0 hM₀)).trans_lt
      (by rw [mul_one_div, div_lt_one (by positivity)]; linarith [mul_nonneg hC0 hM₀]))
    (norm_sub_pos_iff.2 fun heq ↦ hne (φ.injective heq))).trans_eq (one_mul _))⟩

end OptimalControlProblem

end Papers.arxiv_2004_12710
