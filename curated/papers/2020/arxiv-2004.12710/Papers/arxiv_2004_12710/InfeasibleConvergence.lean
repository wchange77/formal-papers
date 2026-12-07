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

public import Papers.arxiv_2004_12710.InfeasibleIPDDP

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Local Quadratic Convergence of Infeasible-IPDDP

Formalization of Theorem 3 (`\eqref{lem1:eq}`, `\eqref{inf:taylor}`, lines 626–672 of
`ms.tex`, `arXiv:2004.12710v1`): local quadratic convergence and
strict contraction of `infeasForwardPass` near a dual-feasible stationary point $w^\star$
($F(w^\star, \mu) = 0$, $\mu > 0$) satisfying Assumption 2.

## Main declarations

- `Papers.arxiv_2004_12710.OptimalControlProblem.infeasible_local_quadratic_convergence`
- `Papers.arxiv_2004_12710.OptimalControlProblem.infeasible_local_quadratic_convergence_of_strict`
- `Papers.arxiv_2004_12710.OptimalControlProblem.infeasible_local_quadratic_convergence_l2`
-/

@[expose] public section

namespace Papers.arxiv_2004_12710

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 1. Definitional Bridges, Coordinate Norms, and Algebraic Helpers -/

section LocalBridges

private lemma infeasQ_fields (P : OptimalControlProblem n m l N) (μ w t) :
    let Q := P.infeasQ μ w t; let x := w.x t.castSucc; let u := w.u t; let s := w.s t
    let V := P.infeasValueModel μ w t.succ
    Q.Qsx = jacobianX P.c x u ∧ Q.Qsu = jacobianU P.c x u ∧
    Q.Qx = P.stageLagrangianX x u s + (jacobianX P.f x u)ᵀ *ᵥ V.1 ∧
    Q.Qu = P.stageLagrangianU x u s + (jacobianU P.f x u)ᵀ *ᵥ V.1 ∧
    Q.Qxx = P.stageLagrangianXX x u s + (jacobianX P.f x u)ᵀ * V.2 * jacobianX P.f x u +
      tensorContract V.1 (tensorXX P.f x u) ∧
    Q.Quu = P.stageLagrangianUU x u s + (jacobianU P.f x u)ᵀ * V.2 * jacobianU P.f x u +
      tensorContract V.1 (tensorUU P.f x u) ∧
    Q.Qxu = P.stageLagrangianXU x u s + (jacobianX P.f x u)ᵀ * V.2 * jacobianU P.f x u +
      tensorContract V.1 (tensorXU P.f x u) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma infeasHatQ_eq (P : OptimalControlProblem n m l N) (μ w t) : P.infeasHatQ μ w t =
    infeasHatQOfQ (P.infeasQ μ w t) (w.s t) (w.y t) (infeasElimResidual (w.s t)
      (P.primalResidual (w.x t.castSucc) (w.u t) (w.y t)) (dualResidual μ (w.s t) (w.y t))) := rfl
private lemma infeasHatQ_fields (P : OptimalControlProblem n m l N) (μ w t) :
    (P.infeasHatQ μ w t).hatQxx = (P.infeasQ μ w t).Qxx +
      (P.infeasQ μ w t).Qxs * (diagMat (w.y t))⁻¹ * diagMat (w.s t) * (P.infeasQ μ w t).Qsx ∧
    (P.infeasHatQ μ w t).hatQuu = (P.infeasQ μ w t).Quu +
      (P.infeasQ μ w t).Qus * (diagMat (w.y t))⁻¹ * diagMat (w.s t) * (P.infeasQ μ w t).Qsu :=
  ⟨rfl, rfl⟩
private lemma infeasCoeffs_eq (P : OptimalControlProblem n m l N) (μ w t) : P.infeasCoeffs μ w t =
    infeasCoeffsOfQ (P.infeasQ μ w t) (w.s t) (w.y t)
      (P.primalResidual (w.x t.castSucc) (w.u t) (w.y t)) (dualResidual μ (w.s t) (w.y t)) := rfl
private lemma infeasOperator_eq (P : OptimalControlProblem n m l N) (μ w t) :
    P.infeasOperator μ w t = (infeasSystemMatrix (P.infeasQ μ w t) (w.s t) (w.y t))⁻¹ := rfl
private lemma infeasSystemMatrix_def_eq (Q : StageQModel n m l) (s y : Fin l → ℝ) :
    infeasSystemMatrix Q s y = Matrix.fromBlocks Q.Quu (Matrix.fromCols Q.Qus 0)
      (Matrix.fromRows Q.Qsu 0) (Matrix.fromBlocks 0 1 (diagMat y) (diagMat s)) := rfl
private lemma infeasValueModel_castSucc_snd_eq (P : OptimalControlProblem n m l N) (μ w t) :
    (P.infeasValueModel μ w t.castSucc).2 = (P.infeasHatQ μ w t).hatQxx +
      (P.infeasHatQ μ w t).hatQxu * (P.infeasCoeffs μ w t).beta := by
  rw [infeasValueModel_castSucc]; rfl
private lemma infeasCoeffs_mat_entries (P : OptimalControlProblem n m l N) (μ w t) :
    let M := -(P.infeasOperator μ w t * Matrix.fromRows (P.infeasQ μ w t).Qux
      (Matrix.fromRows (P.infeasQ μ w t).Qsx (0 : Matrix (Fin l) (Fin n) ℝ)))
    (∀ j i, (P.infeasCoeffs μ w t).beta j i = M (.inl j) i) ∧ (∀ a i,
      (P.infeasCoeffs μ w t).theta a i = M (.inr (.inl a)) i) ∧ (∀ a i,
      (P.infeasCoeffs μ w t).zeta a i = M (.inr (.inr a)) i) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
  fun _ _ ↦ rfl⟩
private lemma infeasControlPolicy_eq (x u) (C : InfeasBackwardCoeffs n m l) (γ xp) :
    infeasControlPolicy x u C γ xp = u + γ • C.alpha + C.beta *ᵥ (xp - x) := rfl
private lemma infeasDualPolicy_eq (x s) (C : InfeasBackwardCoeffs n m l) (γ xp) :
    infeasDualPolicy x s C γ xp = s + γ • C.eta + C.theta *ᵥ (xp - x) := rfl
private lemma infeasSlackPolicy_eq (x y) (C : InfeasBackwardCoeffs n m l) (γ xp) :
    infeasSlackPolicy x y C γ xp = y + γ • C.chi + C.zeta *ᵥ (xp - x) := rfl
private lemma infeasSystemMatrix_mulVec_elim_eq (Q : StageQModel n m l) (s y du ds dy) :
    infeasSystemMatrix Q s y *ᵥ Sum.elim du (Sum.elim ds dy) = Sum.elim (Q.Quu *ᵥ du + Q.Qus *ᵥ ds)
      (Sum.elim (Q.Qsu *ᵥ du + dy) (diagMat y *ᵥ ds + diagMat s *ᵥ dy)) := by
  rw [infeasSystemMatrix_def_eq, fromBlocks_mulVec_sum_elim, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, add_zero, Matrix.fromRows_mulVec, Matrix.zero_mulVec,
    fromBlocks_mulVec_sum_elim, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
  ext (_ | (_ | _)) <;> simp
private lemma infeas_coord_norms_le (w₁ w₂ : InfeasTuple n m l N) :
    (∀ t, ‖w₁.x t - w₂.x t‖ ≤ ‖w₁ - w₂‖) ∧ (∀ t, ‖w₁.u t - w₂.u t‖ ≤ ‖w₁ - w₂‖) ∧
    (∀ t, ‖w₁.s t - w₂.s t‖ ≤ ‖w₁ - w₂‖) ∧ (∀ t, ‖w₁.y t - w₂.y t‖ ≤ ‖w₁ - w₂‖) := by
  simp_rw [InfeasTuple.x_def, InfeasTuple.u_def, InfeasTuple.s_def, InfeasTuple.y_def]
  have h1 := norm_fst_le (w₁ - w₂); have h2 := norm_snd_le (w₁ - w₂)
  have h3 := norm_snd_le (w₁.2 - w₂.2); have h4 := norm_snd_le (w₁.2.2 - w₂.2.2)
  exact ⟨fun t ↦ (norm_le_pi_norm _ t).trans h1,
    fun t ↦ (norm_le_pi_norm _ t).trans ((norm_fst_le (w₁.2 - w₂.2)).trans h2),
    fun t ↦ (norm_le_pi_norm _ t).trans ((norm_fst_le (w₁.2.2 - w₂.2.2)).trans (h3.trans h2)),
    fun t ↦ (norm_le_pi_norm _ t).trans (h4.trans (h3.trans h2))⟩
private lemma infeas_norm_le_of_coords {w₁ w₂ : InfeasTuple n m l N} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t, ‖w₁.x t - w₂.x t‖ ≤ M) (hu : ∀ t, ‖w₁.u t - w₂.u t‖ ≤ M)
    (hs : ∀ t, ‖w₁.s t - w₂.s t‖ ≤ M) (hy : ∀ t, ‖w₁.y t - w₂.y t‖ ≤ M) : ‖w₁ - w₂‖ ≤ M := by
  simp_rw [InfeasTuple.x_def, InfeasTuple.u_def, InfeasTuple.s_def, InfeasTuple.y_def] at *
  exact max_le ((pi_norm_le_iff_of_nonneg hM).2 hx) (max_le ((pi_norm_le_iff_of_nonneg hM).2 hu)
    (max_le ((pi_norm_le_iff_of_nonneg hM).2 hs) ((pi_norm_le_iff_of_nonneg hM).2 hy)))
private lemma infeas_strict_contract {a b M : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hb : b ≤ M * a ^ 2)
    (hMa : M * a ≤ M * (1 / (2 * (M + 1)))) : b < a := hb.trans_lt <| by
  rw [sq, ← mul_assoc]; exact (mul_lt_mul_of_pos_right (hMa.trans_lt (by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith)) ha).trans_eq (one_mul _)

end LocalBridges

/-! ### 2. Positivity, Positive Definiteness, and Uniform Closed-Ball Bounds -/

section LocalNeighborhood

private lemma eventually_posDef_of_symm_of_continuousAt {X : Type*} [TopologicalSpace X] {d : ℕ}
    {M : X → Matrix (Fin d) (Fin d) ℝ} {x₀ : X} (hsymm : ∀ᶠ x in 𝓝 x₀, (M x).IsSymm)
    (hcont : ContinuousAt M x₀) (hpos : (M x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (M x).PosDef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hsymm.mono fun x hx ↦ (posDef_iff_isSymm_and_dotProduct_mulVec_pos _).2
      ⟨hx, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  · let S : Set (Fin d → ℝ) := {v | ‖v‖ = 1}; let q₀ : (Fin d → ℝ) → ℝ := fun v ↦ v ⬝ᵥ (M x₀ *ᵥ v)
    obtain ⟨v₀, hv₀, hv₀_min⟩ := ((by ext v; simp [S] : S = Metric.sphere (0 : Fin d → ℝ) 1) ▸
      isCompact_sphere 0 1).exists_isMinOn ⟨Pi.single ⟨0, hd⟩ 1, by simp [S, Pi.norm_single]⟩
      (continuous_id.dotProduct ((continuous_const (y := M x₀)).matrix_mulVec
        continuous_id)).continuousOn
    have hc₀ : 0 < q₀ v₀ := ((posDef_iff_isSymm_and_dotProduct_mulVec_pos _).1 hpos).2 v₀
      fun h0 ↦ by have h1 : (‖v₀‖ : ℝ) = 1 := hv₀; simp [h0] at h1
    have hnear : ∀ᶠ x in 𝓝 x₀, ‖M x - M x₀‖ < q₀ v₀ / ((d : ℝ) ^ 2 + 1) := by
      simpa [dist_eq_norm] using (Metric.continuousAt_iff'.1 hcont) _ (by positivity)
    filter_upwards [hsymm, hnear] with x hx_symm hx_norm
    refine (posDef_iff_isSymm_and_dotProduct_mulVec_pos _).2 ⟨hx_symm, fun u hu ↦ ?_⟩
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu; let v : Fin d → ℝ := ‖u‖⁻¹ • u
    have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hu0.ne']
    have hdiff : |v ⬝ᵥ ((M x - M x₀) *ᵥ v)| ≤ (d : ℝ) ^ 2 * ‖M x - M x₀‖ := by
      have h1 : ‖(M x - M x₀) *ᵥ v‖ ≤ (d : ℝ) * ‖M x - M x₀‖ :=
        (norm_mulVec_le (M x - M x₀) v).trans_eq (by rw [hv1, mul_one])
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (abs_mul _ _).trans_le (mul_le_mul (norm_le_pi_norm v i)
          (norm_le_pi_norm ((M x - M x₀) *ᵥ v) i) (abs_nonneg _) (norm_nonneg _))).trans ?_)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hv1, one_mul]
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (by ring)
    have hpert : (d : ℝ) ^ 2 * ‖M x - M x₀‖ < q₀ v₀ := ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left
      hx_norm (by positivity))).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hqv : 0 < v ⬝ᵥ (M x *ᵥ v) := by
      rw [show v ⬝ᵥ (M x *ᵥ v) = q₀ v + v ⬝ᵥ ((M x - M x₀) *ᵥ v) from by
        dsimp [q₀]; rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]]
      have hmin : q₀ v₀ ≤ q₀ v := hv₀_min hv1; linarith [neg_abs_le (v ⬝ᵥ ((M x - M x₀) *ᵥ v))]
    rw [show u ⬝ᵥ (M x *ᵥ u) = ‖u‖ ^ 2 * (v ⬝ᵥ (M x *ᵥ v)) from by
      conv_lhs => rw [show u = ‖u‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hu0.ne']]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring]
    exact mul_pos (sq_pos_of_pos hu0) hqv
private lemma cAt_mMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β] {A : X → Matrix α β ℝ}
    {B : X → Matrix β γ ℝ} {x₀ : X} (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) :
    ContinuousAt (fun x ↦ A x * B x) x₀ :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)
private lemma cAt_mTrans {X α β : Type*} [TopologicalSpace X] {A : X → Matrix α β ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) : ContinuousAt (fun x ↦ (A x)ᵀ) x₀ :=
  continuous_id.matrix_transpose.continuousAt.comp hA
private lemma cAt_diag {X : Type*} [TopologicalSpace X] {d : ℕ} {v : X → Fin d → ℝ} {x₀ : X}
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ diagMat (v x)) x₀ := by
  simp_rw [diagMat_def]; exact continuous_id.matrix_diagonal.continuousAt.comp hv
private lemma cAt_mNorm {X α β : Type*} [TopologicalSpace X] [Fintype α] [Fintype β]
    {A : X → Matrix α β ℝ} {x₀ : X} (hA : ContinuousAt A x₀) : ContinuousAt (fun x ↦ ‖A x‖) x₀ :=
  by simpa only [Matrix.norm_def, Function.comp_def, id_eq] using (continuousAt_pi.2 fun i ↦
    continuousAt_pi.2 fun j ↦ (continuous_id.matrix_elem i j).continuousAt.comp hA).norm
private lemma cAt_tc {X : Type*} [TopologicalSpace X] {k a b : ℕ} {v : X → Fin k → ℝ}
    {T : Fin k → (Fin n → ℝ) → (Fin m → ℝ) → Matrix (Fin a) (Fin b) ℝ}
    {x : X → Fin n → ℝ} {u : X → Fin m → ℝ} {w₀ : X} (hv : ContinuousAt v w₀)
    (hxu : ContinuousAt (fun w ↦ (x w, u w)) w₀)
    (hT : ∀ c, Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ T c p.1 p.2)) :
    ContinuousAt (fun w ↦ tensorContract (v w) (fun c ↦ T c (x w) (u w))) w₀ :=
  continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
    simp_rw [tensorContract_apply]; exact tendsto_finsetSum _ fun c _ ↦ ((continuous_apply
      c).continuousAt.comp hv).mul ((continuous_id.matrix_elem i j).continuousAt.comp
      ((hT c).continuousAt.comp hxu))
private lemma cAt_infeas_coords (w₀ : InfeasTuple n m l N) (t : Fin N) :
    ContinuousAt (fun w : InfeasTuple n m l N ↦ w.x t.castSucc) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.u t) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.s t) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.y t) w₀ := by
  simp_rw [InfeasTuple.x_def, InfeasTuple.u_def, InfeasTuple.s_def, InfeasTuple.y_def]
  exact ⟨((continuous_apply _).comp continuous_fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.snd.fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.snd.snd).continuousAt⟩
private lemma isSymm_tmm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) {V : Matrix (Fin a) (Fin a) ℝ}
    (hV : V.IsSymm) : (Aᵀ * V * A).IsSymm := by
  change _ = _; simp [Matrix.transpose_mul, hV.eq, Matrix.mul_assoc]
private lemma isSymm_tc {k d : ℕ} (v : Fin k → ℝ) (T : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (hT : ∀ a, (T a).IsSymm) : (tensorContract v T).IsSymm := by
  change _ = _; rw [tensorContract_transpose]; congr 1; exact funext hT
private lemma cAt_infeasQ_parts (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : InfeasTuple n m l N} (t : Fin N)
    (hV : ContinuousAt (fun w ↦ P.infeasValueModel μ w t.succ) w₀) :
    ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qsx) w₀ ∧
      ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qsu) w₀ ∧
      ContinuousAt (fun w ↦ (P.infeasQ μ w t).Quu) w₀ ∧
      ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qxu) w₀ := by
  obtain ⟨hx, hu, hs, _⟩ := cAt_infeas_coords w₀ t; have hxu := hx.prodMk hu
  have hfx := (continuous_jacobianX hP.1).continuousAt.comp hxu
  have hfu := (continuous_jacobianU hP.1).continuousAt.comp hxu
  have hVx := continuous_fst.continuousAt.comp hV; have hVxx := continuous_snd.continuousAt.comp hV
  refine ⟨by simp_rw [(P.infeasQ_fields μ _ t).1]
             exact (continuous_jacobianX hP.2.1).continuousAt.comp hxu,
    by simp_rw [(P.infeasQ_fields μ _ t).2.1]
       exact (continuous_jacobianU hP.2.1).continuousAt.comp hxu,
    by simp_rw [(P.infeasQ_fields μ _ t).2.2.2.2.2.1, P.stageLagrangianUU_eq hP]
       exact (((continuous_partialHessUU hP.2.2.1).continuousAt.comp hxu).add (cAt_tc hs hxu fun a
         ↦ continuous_partialHessUU (contDiff_component hP.2.1 a))).add (cAt_mMul (cAt_mMul
         (cAt_mTrans hfu) hVxx) hfu) |>.add (cAt_tc hVx hxu fun a ↦
           continuous_partialHessUU (contDiff_component hP.1 a)),
    by simp_rw [(P.infeasQ_fields μ _ t).2.2.2.2.2.2, P.stageLagrangianXU_eq hP]
       exact (((continuous_partialHessXU hP.2.2.1).continuousAt.comp hxu).add (cAt_tc hs hxu fun a
         ↦ continuous_partialHessXU (contDiff_component hP.2.1 a))).add (cAt_mMul (cAt_mMul
         (cAt_mTrans hfx) hVxx) hfu) |>.add (cAt_tc hVx hxu fun a ↦
           continuous_partialHessXU (contDiff_component hP.1 a))⟩
private lemma eventually_infeas_good (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {wStar : InfeasTuple n m l N} (hwStar : P.IsStrictDualFeasible wStar)
    (has : P.SatisfiesAssumption2Infeas μ wStar) : ∀ᶠ w in 𝓝 wStar,
      (∀ t : Fin N, VecLT 0 (w.s t) ∧ VecLT 0 (w.y t)) ∧ P.SatisfiesAssumption2Infeas μ w ∧
      (∀ t : Fin (N + 1), (P.infeasValueModel μ w t).2.IsSymm) := by
  have hcontV := P.continuousAt_infeasBackward μ hP hwStar has
  have hpos_sy : ∀ t : Fin N, ∀ᶠ w in 𝓝 wStar, VecLT 0 (w.s t) ∧ VecLT 0 (w.y t) := fun t ↦ by
    obtain ⟨_, _, hs_c, hy_c⟩ := cAt_infeas_coords wStar t
    exact (eventually_all.2 fun i ↦ ((continuous_apply i).continuousAt.comp hs_c).eventually
      (isOpen_Ioi.mem_nhds (hwStar.1 t i))).and (eventually_all.2 fun i ↦
        ((continuous_apply i).continuousAt.comp hy_c).eventually (isOpen_Ioi.mem_nhds
          (hwStar.2.1 t i)))
  have hinv_diag : ∀ {s y : Fin l → ℝ}, VecLT 0 y → ((diagMat y)⁻¹ * diagMat s).IsSymm := fun hy ↦
    by rw [inv_diagMat fun i ↦ (hy i).ne', diagMat_mul_diagMat]; exact isSymm_diagMat _
  have hhat_of : ∀ (t : Fin N), (∀ᶠ w in 𝓝 wStar, (P.infeasValueModel μ w t.succ).2.IsSymm) →
      ∀ᶠ w in 𝓝 wStar, (P.infeasHatQ μ w t).hatQuu.PosDef := fun t hV ↦ by
    obtain ⟨_, hQsu, hQuu, _⟩ := cAt_infeasQ_parts P μ hP t (hcontV t.succ)
    obtain ⟨_, _, hs, hy⟩ := cAt_infeas_coords wStar t
    refine eventually_posDef_of_symm_of_continuousAt ?_ (by
      simp_rw [(P.infeasHatQ_fields μ _ t).2, StageQModel.Qus_def]
      exact hQuu.add (cAt_mMul (cAt_mMul (cAt_mMul (cAt_mTrans hQsu) (ContinuousAt.matrix_inv
        (cAt_diag hy) (hwStar.2.1 t).isUnit_diagMat_of_pos)) (cAt_diag hs)) hQsu)) (has t)
    filter_upwards [hV, hpos_sy t] with w hwV ⟨_, hwy⟩
    have hQuu_s : (P.infeasQ μ w t).Quu.IsSymm := by
      rw [(P.infeasQ_fields μ w t).2.2.2.2.2.1, P.stageLagrangianUU_eq hP]
      exact (((partialHessUU_isSymm hP.2.2.1.contDiffAt).add (isSymm_tc _ _ fun a ↦
        partialHessUU_isSymm (contDiff_component hP.2.1 a).contDiffAt)).add
        (isSymm_tmm _ hwV)).add (isSymm_tc _ _ fun a ↦
          partialHessUU_isSymm (contDiff_component hP.1 a).contDiffAt)
    rw [(P.infeasHatQ_fields μ w t).2, StageQModel.Qus_def, Matrix.mul_assoc
      ((P.infeasQ μ w t).Qsu)ᵀ, Matrix.mul_assoc ((P.infeasQ μ w t).Qsu)ᵀ, ← Matrix.mul_assoc]
    exact hQuu_s.add (isSymm_tmm _ (hinv_diag hwy))
  have hsymm_all : ∀ t : Fin (N + 1), ∀ᶠ w in 𝓝 wStar, (P.infeasValueModel μ w t).2.IsSymm :=
    fin_backward_induction (N := N) (Eventually.of_forall fun w ↦ by
      rw [infeasValueModel_last]; exact hessianMat_isSymm hP.2.2.2.contDiffAt) fun t hVsucc ↦ by
      filter_upwards [hVsucc, hpos_sy t, hhat_of t hVsucc] with w hwV ⟨_, hwy⟩ hhat
      have hQxx_s : (P.infeasQ μ w t).Qxx.IsSymm := by
        rw [(P.infeasQ_fields μ w t).2.2.2.2.1, P.stageLagrangianXX_eq hP]
        exact (((partialHessXX_isSymm hP.2.2.1.contDiffAt).add (isSymm_tc _ _ fun a ↦
          partialHessXX_isSymm (contDiff_component hP.2.1 a).contDiffAt)).add
          (isSymm_tmm _ hwV)).add (isSymm_tc _ _ fun a ↦
            partialHessXX_isSymm (contDiff_component hP.1 a).contDiffAt)
      have hhatQxx : (P.infeasHatQ μ w t).hatQxx.IsSymm := by
        rw [(P.infeasHatQ_fields μ w t).1, StageQModel.Qxs_def, Matrix.mul_assoc
          ((P.infeasQ μ w t).Qsx)ᵀ, Matrix.mul_assoc ((P.infeasQ μ w t).Qsx)ᵀ, ← Matrix.mul_assoc]
        exact hQxx_s.add (isSymm_tmm _ (hinv_diag hwy))
      rw [infeasValueModel_castSucc_snd_eq, infeasCoeffs_eq, infeasCoeffsOfQ_beta_eq
          (P.infeasQ μ w t) (w.s t) (w.y t) _ _ hwy (by rw [← infeasHatQ_eq]; exact hhat),
        ← infeasHatQ_eq, InfeasHatQ.hatQux_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
      exact hhatQxx.add (by simpa [Matrix.transpose_transpose] using (isSymm_tmm
        ((P.infeasHatQ μ w t).hatQxuᵀ) (by change _ = _; rw [Matrix.transpose_nonsing_inv,
          ((posDef_iff_isSymm_and_dotProduct_mulVec_pos _).1 hhat).1])).neg)
  filter_upwards [eventually_all.2 hpos_sy, eventually_all.2 fun t ↦ hhat_of t (hsymm_all _),
    eventually_all.2 hsymm_all] with w h1 h2 h3
  exact ⟨h1, (satisfiesAssumption2Infeas_iff P μ w).2 h2, h3⟩
private abbrev InfeasBallEnv (P : OptimalControlProblem n m l N) (μ : ℝ)
    (wStar : InfeasTuple n m l N) (εbar B : ℝ) : Prop :=
  ∀ w ∈ Metric.closedBall wStar εbar,
    (∀ t : Fin N, VecLT 0 (w.s t) ∧ VecLT 0 (w.y t)) ∧ P.SatisfiesAssumption2Infeas μ w ∧
    (∀ t : Fin (N + 1), (P.infeasValueModel μ w t).2.IsSymm) ∧
    (∀ t : Fin (N + 1), ‖(P.infeasValueModel μ w t).1‖ ≤ B ∧
      ‖(P.infeasValueModel μ w t).2‖ ≤ B) ∧
    (∀ t : Fin N, ‖(P.infeasQ μ w t).Qxu‖ ≤ B ∧ ‖(P.infeasQ μ w t).Qxs‖ ≤ B ∧
      ‖P.infeasOperator μ w t‖ ≤ B ∧ ‖(P.infeasCoeffs μ w t).beta‖ ≤ B ∧
      ‖(P.infeasCoeffs μ w t).theta‖ ≤ B ∧ ‖(P.infeasCoeffs μ w t).zeta‖ ≤ B ∧
      ‖jacobianX P.f (w.x t.castSucc) (w.u t)‖ ≤ B ∧
      ‖jacobianU P.f (w.x t.castSucc) (w.u t)‖ ≤ B ∧ ‖w.s t‖ ≤ B)
private lemma infeas_closedBall_env (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {wStar : InfeasTuple n m l N} (hwStar : P.IsStrictDualFeasible wStar)
    (has : P.SatisfiesAssumption2Infeas μ wStar) :
    ∃ εbar > 0, εbar ≤ 1 ∧ ∃ B ≥ 0, P.InfeasBallEnv μ wStar εbar B := by
  rcases Metric.eventually_nhds_iff_ball.1 (eventually_infeas_good P μ hP hwStar has) with
    ⟨δ₀, hδ₀, hball₀⟩
  have hcontV := P.continuousAt_infeasBackward μ hP hwStar has
  have hcontP := fun t ↦ (P.infeasible_backward_continuity μ hP hwStar has t).2
  let g : (Fin (N + 1) × Fin 2) ⊕ (Fin N × Fin 9) → InfeasTuple n m l N → ℝ
    | .inl (t, 0), w => ‖(P.infeasValueModel μ w t).1‖
    | .inl (t, 1), w => ‖(P.infeasValueModel μ w t).2‖
    | .inr (t, 0), w => ‖(P.infeasQ μ w t).Qxu‖ | .inr (t, 1), w => ‖(P.infeasQ μ w t).Qxs‖
    | .inr (t, 2), w => ‖P.infeasOperator μ w t‖ | .inr (t, 3), w => ‖(P.infeasCoeffs μ w t).beta‖
    | .inr (t, 4), w => ‖(P.infeasCoeffs μ w t).theta‖
    | .inr (t, 5), w => ‖(P.infeasCoeffs μ w t).zeta‖
    | .inr (t, 6), w => ‖jacobianX P.f (w.x t.castSucc) (w.u t)‖
    | .inr (t, 7), w => ‖jacobianU P.f (w.x t.castSucc) (w.u t)‖ | .inr (t, 8), w => ‖w.s t‖
  have hg : ∀ p, ContinuousAt (g p) wStar := by
    rintro (⟨t, i⟩ | ⟨t, i⟩)
    · fin_cases i <;> [exact (continuous_fst.continuousAt.comp (hcontV t)).norm;
        exact cAt_mNorm (continuous_snd.continuousAt.comp (hcontV t))]
    · obtain ⟨hx, hu, hs, _⟩ := cAt_infeas_coords wStar t; have hxu := hx.prodMk hu
      obtain ⟨hQsx, _, _, hQxu⟩ := cAt_infeasQ_parts P μ hP t (hcontV t.succ)
      have hQxs : ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qxs) wStar := by
        simp_rw [StageQModel.Qxs_def]; exact cAt_mTrans hQsx
      have hQux : ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qux) wStar := by
        simp_rw [StageQModel.Qux_def]; exact cAt_mTrans hQxu
      let M := fun w ↦ -(P.infeasOperator μ w t * Matrix.fromRows (P.infeasQ μ w t).Qux
        (Matrix.fromRows (P.infeasQ μ w t).Qsx (0 : Matrix (Fin l) (Fin n) ℝ)))
      have hM : ContinuousAt M wStar := (cAt_mMul (hcontP t) (continuousAt_pi.2 fun
        | .inl j => continuousAt_pi.1 hQux j | .inr (.inl a) => continuousAt_pi.1 hQsx a
        | .inr (.inr _) => continuousAt_const)).neg
      have hcol : ∀ {a : ℕ} (A : InfeasTuple n m l N → Matrix (Fin a) (Fin n) ℝ)
          (idx : Fin a → Fin m ⊕ (Fin l ⊕ Fin l)), (∀ w b j, A w b j = M w (idx b) j) →
          ContinuousAt (fun w ↦ ‖A w‖) wStar := fun A idx hA ↦ cAt_mNorm <| continuousAt_pi.2
        fun b ↦ continuousAt_pi.2 fun j ↦ ((continuous_id.matrix_elem (idx b) j).continuousAt.comp
          hM).congr (Eventually.of_forall fun w ↦ (hA w b j).symm)
      fin_cases i <;> [exact cAt_mNorm hQxu; exact cAt_mNorm hQxs; exact cAt_mNorm (hcontP t);
        exact hcol _ Sum.inl (fun w j k ↦ (infeasCoeffs_mat_entries P μ w t).1 j k);
        exact hcol _ (.inr ∘ .inl) (fun w a k ↦ (infeasCoeffs_mat_entries P μ w t).2.1 a k);
        exact hcol _ (.inr ∘ .inr) (fun w a k ↦ (infeasCoeffs_mat_entries P μ w t).2.2 a k);
        exact cAt_mNorm ((continuous_jacobianX hP.1).continuousAt.comp hxu);
        exact cAt_mNorm ((continuous_jacobianU hP.1).continuousAt.comp hxu); exact hs.norm]
  obtain ⟨ε₁, hε₁, hε₁1, B, hB0, hB⟩ := exists_closedBall_bound_of_continuousAt_family hg
  refine ⟨min ε₁ (δ₀ / 2), lt_min hε₁ (half_pos hδ₀), (min_le_left _ _).trans hε₁1, B, hB0,
    fun w hw ↦ ?_⟩
  obtain ⟨hsy, hasw, hsymm⟩ := hball₀ w
    ((Metric.mem_closedBall.1 hw).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))
  have hle : ∀ p, g p w ≤ B := fun p ↦ (le_abs_self (g p w)).trans
    (hB p w (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hw).trans (min_le_left _ _))))
  exact ⟨hsy, hasw, hsymm, fun t ↦ ⟨hle (.inl (t, 0)), hle (.inl (t, 1))⟩, fun t ↦
    ⟨hle (.inr (t, 0)), hle (.inr (t, 1)), hle (.inr (t, 2)), hle (.inr (t, 3)), hle (.inr (t, 4)),
      hle (.inr (t, 5)), hle (.inr (t, 6)), hle (.inr (t, 7)), hle (.inr (t, 8))⟩⟩

end LocalNeighborhood

/-! ### 3. Stage Taylor Expansions and Backward Value Induction -/

section TaylorAndBackwardBounds

private abbrev InfeasValueQuadBound (P : OptimalControlProblem n m l N) (μ : ℝ)
    (wStar : InfeasTuple n m l N) (εbar : ℝ) (t : Fin (N + 1)) (C : ℝ) : Prop :=
  ∀ w : InfeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u → w ∈ Metric.closedBall wStar εbar →
    ‖(P.infeasValueModel μ wStar t).1 - (P.infeasValueModel μ w t).1 -
      (P.infeasValueModel μ w t).2 *ᵥ (wStar.x t - w.x t)‖ ≤ C * ‖w - wStar‖ ^ 2
private lemma infeas_stage_grad_taylor {d : ℕ} {gq gqS : Fin d → ℝ}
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
  let r1 := gqS - gq - (Hqx *ᵥ dx + Hqu *ᵥ du); let r3 := JcSᵀ *ᵥ ds - Jcᵀ *ᵥ ds
  let r2 := JcSᵀ *ᵥ s - Jcᵀ *ᵥ s - (Tcx *ᵥ dx + Tcu *ᵥ du)
  let r4 := JfSᵀ *ᵥ V1 - Jfᵀ *ᵥ V1 - (Tfx *ᵥ dx + Tfu *ᵥ du)
  let r5 := JfSᵀ *ᵥ (VS1 - V1) - Jfᵀ *ᵥ (VS1 - V1)
  rw [show (gqS + JcSᵀ *ᵥ sS + JfSᵀ *ᵥ VS1) - (gq + Jcᵀ *ᵥ s + Jfᵀ *ᵥ V1) -
      ((Hqx + Tcx + Jfᵀ * V2 * Jfx + Tfx) *ᵥ dx + (Hqu + Tcu + Jfᵀ * V2 * Jfu + Tfu) *ᵥ du +
        Jcᵀ *ᵥ ds) = r1 + r2 + r3 + r4 + r5 + Jfᵀ *ᵥ r_v from by
    rw [hss, show JfSᵀ *ᵥ VS1 = JfSᵀ *ᵥ V1 + JfSᵀ *ᵥ (VS1 - V1) from by
        rw [← Matrix.mulVec_add]; congr 1; abel, Matrix.mulVec_add,
      show (Hqx + Tcx + Jfᵀ * V2 * Jfx + Tfx) *ᵥ dx + (Hqu + Tcu + Jfᵀ * V2 * Jfu + Tfu) *ᵥ du =
        (Hqx + Tcx + Tfx) *ᵥ dx + (Hqu + Tcu + Tfu) *ᵥ du + Jfᵀ *ᵥ (V2 *ᵥ (Jfx *ᵥ dx + Jfu *ᵥ du))
        from by simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]; abel,
      hVlin, Matrix.mulVec_sub Jfᵀ (VS1 - V1) r_v]
    simp only [r1, r2, r3, r4, r5, Matrix.add_mulVec]; abel]
  have he : 0 ≤ e := (norm_nonneg _).trans hdxu
  have hsq : ‖(dx, du)‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdxu 2
  have hr3 : ‖r3‖ ≤ Lc * e ^ 2 := (hc_l.trans (by gcongr : _ ≤ Lc * e * e)).trans_eq (by ring)
  have hr5 : ‖r5‖ ≤ Lf * K_v * e ^ 2 :=
    (hf_l.trans (by gcongr : _ ≤ Lf * (K_v * e) * e)).trans_eq (by ring)
  have hr6 : ‖Jfᵀ *ᵥ r_v‖ ≤ (n : ℝ) * B * K_v * e ^ 2 := by
    grw [norm_mulVec_le, Matrix.norm_transpose, hBJf, hrv]; exact le_of_eq (by ring)
  have htri : ‖r1 + r2 + r3 + r4 + r5 + Jfᵀ *ᵥ r_v‖ ≤ ‖r1‖ + ‖r2‖ + ‖r3‖ + ‖r4‖ + ‖r5‖ +
      ‖Jfᵀ *ᵥ r_v‖ := by grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  linarith [hq.trans (by gcongr : _ ≤ Lq * e ^ 2), hc_q.trans (by gcongr : _ ≤ Lc * B * e ^ 2),
    hf_q.trans (by gcongr : _ ≤ Lf * B * e ^ 2)]
private lemma infeas_stage_step_bounds (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC3)
    {wStar : InfeasTuple n m l N} (hdynStar : P.IsDynamicallyFeasible wStar.x wStar.u)
    (hF : P.infeasStationarityMap μ wStar = 0)
    {εbar B : ℝ} (hε0 : 0 < εbar) (hε1 : εbar ≤ 1) (hB0 : 0 ≤ B)
    (henv : P.InfeasBallEnv μ wStar εbar B) (t : Fin N) {C_next : ℝ} (hCn : 0 ≤ C_next)
    (hIH : P.InfeasValueQuadBound μ wStar εbar t.succ C_next) :
    ∃ D_t ≥ 0, ∃ C_t ≥ 0, ∀ w : InfeasTuple n m l N, P.IsDynamicallyFeasible w.x w.u →
      w ∈ Metric.closedBall wStar εbar →
      let C := P.infeasCoeffs μ w t; let dx := wStar.x t.castSucc - w.x t.castSucc
      ‖(wStar.u t - w.u t) - (C.alpha + C.beta *ᵥ dx)‖ ≤ D_t * ‖w - wStar‖ ^ 2 ∧
      ‖(wStar.s t - w.s t) - (C.eta + C.theta *ᵥ dx)‖ ≤ D_t * ‖w - wStar‖ ^ 2 ∧
      ‖(wStar.y t - w.y t) - (C.chi + C.zeta *ᵥ dx)‖ ≤ D_t * ‖w - wStar‖ ^ 2 ∧
      ‖(P.infeasValueModel μ wStar t.castSucc).1 - (P.infeasValueModel μ w t.castSucc).1 -
        (P.infeasValueModel μ w t.castSucc).2 *ᵥ dx‖ ≤ C_t * ‖w - wStar‖ ^ 2 := by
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
  let K_v := (n : ℝ) * B * Lf + C_next
  let C_qx := Lqx + Lcx * B + Lcx + Lfx * B + Lfx * K_v + (n : ℝ) * B * K_v
  let C_qu := Lqu + Lcu * B + Lcu + Lfu * B + Lfu * K_v + (n : ℝ) * B * K_v
  let D_t : ℝ := ((m + (l + l) : ℕ) : ℝ) * B * max C_qu (max Lc 1)
  refine ⟨D_t, by positivity, C_qx + ((m : ℝ) + (l : ℝ)) * B * D_t, by positivity,
    fun w hdyn hw ↦ ?_⟩
  let x := w.x t.castSucc; let u := w.u t; let s := w.s t; let y := w.y t
  let xS := wStar.x t.castSucc; let uS := wStar.u t; let sS := wStar.s t; let yS := wStar.y t
  let dx := xS - x; let du := uS - u; let ds := sS - s; let dy := yS - y
  let dx' := wStar.x t.succ - w.x t.succ
  let V := P.infeasValueModel μ w t.succ; let VS := P.infeasValueModel μ wStar t.succ
  obtain ⟨hsy, hasw, hsymm, hBV, hBt⟩ := henv w hw
  obtain ⟨hQxuB, hQxsB, hPB, _, _, _, hBfx, hBfu, hBs⟩ := hBt t
  have hn := infeas_coord_norms_le w wStar
  have hdxu : ‖(dx, du)‖ ≤ ‖w - wStar‖ :=
    max_le (norm_sub_rev xS x ▸ hn.1 t.castSucc) (norm_sub_rev uS u ▸ hn.2.1 t)
  have hds : ‖ds‖ ≤ ‖w - wStar‖ := norm_sub_rev sS s ▸ hn.2.2.1 t
  have hdy : ‖dy‖ ≤ ‖w - wStar‖ := norm_sub_rev yS y ▸ hn.2.2.2 t
  have hxu : (x, u) ∈ Metric.closedBall p₀ εbar := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm, show (x, u) - p₀ = -(dx, du) from by ext <;> simp [dx, du, xS, uS, p₀],
      norm_neg]; exact hdxu.trans (Metric.mem_closedBall.1 hw)
  obtain ⟨hf_lip, hf_tay⟩ := hLf x xS u uS hxu hp₀
  rw [show P.f xS uS - P.f x u = dx' from by
    dsimp [dx', xS, uS, x, u]; rw [hdynStar t, hdyn t]] at hf_lip hf_tay
  let e_f := dx' - (jacobianX P.f x u *ᵥ dx + jacobianU P.f x u *ᵥ du)
  let e_V := VS.1 - V.1 - V.2 *ᵥ dx'; let r_v := V.2 *ᵥ e_f + e_V
  have hw1 : ‖w - wStar‖ ≤ 1 := (dist_eq_norm w wStar ▸ Metric.mem_closedBall.1 hw).trans hε1
  have hsq1 : ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖ := by nlinarith [norm_nonneg (w - wStar)]
  have hV_norm : ‖VS.1 - V.1‖ ≤ K_v * ‖w - wStar‖ := by
    rw [show VS.1 - V.1 = V.2 *ᵥ dx' + e_V from by dsimp [e_V]; abel]
    grw [norm_add_le, norm_mulVec_le, (hBV t.succ).2, hf_lip, hdxu, hIH w hdyn hw, hsq1]
    exact le_of_eq (by dsimp [K_v]; ring)
  have hr_v_norm : ‖r_v‖ ≤ K_v * ‖w - wStar‖ ^ 2 := by
    dsimp only [r_v]; grw [norm_add_le, norm_mulVec_le, (hBV t.succ).2, hf_tay, hdxu, hIH w hdyn hw]
    exact le_of_eq (by dsimp [K_v]; ring)
  have hVlin : V.2 *ᵥ (jacobianX P.f x u *ᵥ dx + jacobianU P.f x u *ᵥ du) = (VS.1 - V.1) - r_v :=
    by dsimp only [r_v, e_V, e_f]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
  have hq1 := (hP.isC2.2.2.1.of_le one_le_two).differentiable one_ne_zero
  have hc1 := (hP.isC2.2.1.of_le one_le_two).differentiable one_ne_zero
  obtain ⟨hQuS, hrpS, hrdS⟩ := (P.infeasStationarityMap_eq_zero_iff μ wStar).1 hF
  let Q := P.infeasQ μ w t; let C := P.infeasCoeffs μ w t
  let rp := P.primalResidual x u y; let rd := dualResidual μ s y
  have hQf := P.infeasQ_fields μ w t; have hQfS := P.infeasQ_fields μ wStar t
  have hCqx : ‖(P.infeasQ μ wStar t).Qx - Q.Qx - (Q.Qxx *ᵥ dx + Q.Qxu *ᵥ du + Q.Qxs *ᵥ ds)‖ ≤
      C_qx * ‖w - wStar‖ ^ 2 := by
    rw [show Q = P.infeasQ μ w t from rfl, hQfS.2.2.1, hQf.2.2.1, hQf.2.2.2.2.1, hQf.2.2.2.2.2.2,
      StageQModel.Qxs_def, hQf.1, P.stageLagrangianX_eq sS (hq1 _) (hc1 _), P.stageLagrangianX_eq
      s (hq1 _) (hc1 _), P.stageLagrangianXX_eq hP.isC2, P.stageLagrangianXU_eq hP.isC2]
    exact infeas_stage_grad_taylor (sS := sS) (ds := ds) hB0 hLqx0 hLcx0 hLfx0 (by positivity) hdxu
      hds hBs (hBV t.succ).1 hBfx hV_norm hr_v_norm (by dsimp [ds]; abel) hVlin
      (hLqx x xS u uS hxu hp₀).2 (hLcx ds x xS u uS hxu hp₀).1 (hLcx s x xS u uS hxu hp₀).2
      (hLfx (VS.1 - V.1) x xS u uS hxu hp₀).1 (hLfx V.1 x xS u uS hxu hp₀).2
  have hCqu : ‖Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds‖ ≤ C_qu * ‖w - wStar‖ ^ 2 := by
    rw [show Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds = -((P.infeasQ μ wStar t).Qu - Q.Qu -
        (Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds)) from by rw [hQuS t]; abel, norm_neg,
      show Q = P.infeasQ μ w t from rfl, hQfS.2.2.2.1, hQf.2.2.2.1, StageQModel.Qux_def,
      hQf.2.2.2.2.2.2, hQf.2.2.2.2.2.1, StageQModel.Qus_def, hQf.2.1,
      P.stageLagrangianU_eq sS (hq1 _) (hc1 _), P.stageLagrangianU_eq s (hq1 _) (hc1 _),
      P.stageLagrangianXU_eq hP.isC2, P.stageLagrangianUU_eq hP.isC2, Matrix.transpose_add,
      Matrix.transpose_add, Matrix.transpose_add, ← partialHessUX_def, tensorContract_transpose,
      tensorContract_transpose, ← tensorUX_def P.c, ← tensorUX_def P.f, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (hsymm t.succ).eq, ← Matrix.mul_assoc]
    exact infeas_stage_grad_taylor (sS := sS) (ds := ds) hB0 hLqu0 hLcu0 hLfu0 (by positivity) hdxu
      hds hBs (hBV t.succ).1 hBfu hV_norm hr_v_norm (by dsimp [ds]; abel) hVlin
      (hLqu x xS u uS hxu hp₀).2 (hLcu ds x xS u uS hxu hp₀).1 (hLcu s x xS u uS hxu hp₀).2
      (hLfu (VS.1 - V.1) x xS u uS hxu hp₀).1 (hLfu V.1 x xS u uS hxu hp₀).2
  have hCrp : ‖rp + Q.Qsx *ᵥ dx + Q.Qsu *ᵥ du + dy‖ ≤ Lc * ‖w - wStar‖ ^ 2 := by
    rw [show rp + Q.Qsx *ᵥ dx + Q.Qsu *ᵥ du + dy = -(P.c xS uS - P.c x u -
        (jacobianX P.c x u *ᵥ dx + jacobianU P.c x u *ᵥ du)) from by
      rw [show Q = P.infeasQ μ w t from rfl, hQf.1, hQf.2.1]; ext a
      have ha := congr_fun (hrpS t) a; simp [rp, dy, primalResidual_apply] at ha ⊢; linarith,
      norm_neg]; exact (hLc x xS u uS hxu hp₀).2.trans (by gcongr)
  have hCrd : ‖rd + diagMat y *ᵥ ds + diagMat s *ᵥ dy‖ ≤ 1 * ‖w - wStar‖ ^ 2 := by
    rw [show rd + diagMat y *ᵥ ds + diagMat s *ᵥ dy = -hadamardProd ds dy from by
      ext a; have ha := congr_fun (hrdS t) a
      simp only [dualResidual_apply, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        diagMat_mulVec, hadamardProd_apply, ds, dy, rd] at ha ⊢
      rw [show μ = sS a * yS a from by linarith]; ring,
      norm_neg, one_mul, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro a; rw [hadamardProd_apply, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul ((norm_le_pi_norm ds a).trans hds) ((norm_le_pi_norm dy a).trans hdy)
      (abs_nonneg _) (norm_nonneg _)
  let uHat := C.alpha + C.beta *ᵥ dx; let sHat := C.eta + C.theta *ᵥ dx
  let yHat := C.chi + C.zeta *ᵥ dx
  have hunit := isUnit_infeasSystemMatrix Q (hsy t).2 (hasw t)
  have hcoeffs := infeasSystemMatrix_mulVec_coeffs Q s y rp rd hunit dx
  dsimp only at hcoeffs; rw [← infeasCoeffs_eq] at hcoeffs
  let rhs := Sum.elim (Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds)
    (Sum.elim (rp + Q.Qsx *ᵥ dx + Q.Qsu *ᵥ du + dy) (rd + diagMat y *ᵥ ds + diagMat s *ᵥ dy))
  have hsol : Sum.elim (du - uHat) (Sum.elim (ds - sHat) (dy - yHat)) =
      P.infeasOperator μ w t *ᵥ rhs := by
    have hsys : infeasSystemMatrix Q s y *ᵥ
        Sum.elim (du - uHat) (Sum.elim (ds - sHat) (dy - yHat)) = rhs := by
      rw [show Sum.elim (du - uHat) (Sum.elim (ds - sHat) (dy - yHat)) = Sum.elim du
        (Sum.elim ds dy) - Sum.elim uHat (Sum.elim sHat yHat) from by ext (_ | (_ | _)) <;> rfl,
        Matrix.mulVec_sub, hcoeffs, infeasSystemMatrix_mulVec_elim_eq, Matrix.fromRows_mulVec,
        Matrix.fromRows_mulVec, Matrix.zero_mulVec]
      ext (_ | (_ | _)) <;> simp [rhs] <;> ring
    rw [← hsys, infeasOperator_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec]
  have hrhs_norm : ‖rhs‖ ≤ max C_qu (max Lc 1) * ‖w - wStar‖ ^ 2 := (norm_sum_elim_le _ _).trans
    (max_le (hCqu.trans (by gcongr; exact le_max_left _ _)) ((norm_sum_elim_le _ _).trans
      (max_le (hCrp.trans (by gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)))
        (hCrd.trans (by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _))))))
  have hsol_norm : ‖Sum.elim (du - uHat) (Sum.elim (ds - sHat) (dy - yHat))‖ ≤
      D_t * ‖w - wStar‖ ^ 2 := hsol ▸ (norm_mulVec_le_card _ _).trans (by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    grw [hPB, hrhs_norm]; exact le_of_eq (by dsimp [D_t]; ring))
  have hdu : ‖du - uHat‖ ≤ D_t * ‖w - wStar‖ ^ 2 := (norm_sum_left_le _).trans hsol_norm
  have hds' : ‖ds - sHat‖ ≤ D_t * ‖w - wStar‖ ^ 2 :=
    (norm_sum_left_le _).trans ((norm_sum_right_le _).trans hsol_norm)
  refine ⟨hdu, hds', (norm_sum_right_le _).trans ((norm_sum_right_le _).trans hsol_norm), ?_⟩
  rw [show (P.infeasValueModel μ wStar t.castSucc).1 - (P.infeasValueModel μ w t.castSucc).1 -
      (P.infeasValueModel μ w t.castSucc).2 *ᵥ dx = ((P.infeasQ μ wStar t).Qx - Q.Qx -
      (Q.Qxx *ᵥ dx + Q.Qxu *ᵥ du + Q.Qxs *ᵥ ds)) + (Q.Qxu *ᵥ (du - uHat) + Q.Qxs *ᵥ (ds - sHat))
    from by rw [P.infeasValueModel_fst_eq_Qx_of_stationarity hF t,
      P.infeasValueModel_fst_eq_Q_coeffs μ t (hsy t).2 (hasw t), P.infeasValueModel_snd_eq_Q_coeffs
      μ t (hsy t).2 (hasw t)]; simp only [Q, C, uHat, sHat, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel]
  grw [norm_add_le, norm_add_le, hCqx, norm_mulVec_le, norm_mulVec_le, hQxuB, hQxsB, hdu, hds']
  exact le_of_eq (by ring)
private lemma infeas_backward_quad_bounds (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC3)
    {wStar : InfeasTuple n m l N} (hdynStar : P.IsDynamicallyFeasible wStar.x wStar.u)
    (hF : P.infeasStationarityMap μ wStar = 0) {εbar B : ℝ} (hε0 : 0 < εbar) (hε1 : εbar ≤ 1)
    (hB0 : 0 ≤ B) (henv : P.InfeasBallEnv μ wStar εbar B) :
    ∃ D ≥ 0, ∀ (t : Fin N) (w : InfeasTuple n m l N), P.IsDynamicallyFeasible w.x w.u →
      w ∈ Metric.closedBall wStar εbar →
      let C := P.infeasCoeffs μ w t; let dx := wStar.x t.castSucc - w.x t.castSucc
      ‖(wStar.u t - w.u t) - (C.alpha + C.beta *ᵥ dx)‖ ≤ D * ‖w - wStar‖ ^ 2 ∧
      ‖(wStar.s t - w.s t) - (C.eta + C.theta *ᵥ dx)‖ ≤ D * ‖w - wStar‖ ^ 2 ∧
      ‖(wStar.y t - w.y t) - (C.chi + C.zeta *ᵥ dx)‖ ≤ D * ‖w - wStar‖ ^ 2 := by
  have hV_all : ∀ t : Fin (N + 1), ∃ C_t ≥ 0, P.InfeasValueQuadBound μ wStar εbar t C_t :=
    fin_backward_induction (N := N) (by
      obtain ⟨Lp, hLp0, hLp⟩ := gradVec_quad_taylor_bound hP.2.2.2 (wStar.x (Fin.last N)) εbar
      refine ⟨Lp, hLp0, fun w _ hw ↦ ?_⟩; rw [infeasValueModel_last, infeasValueModel_last]
      have hxN := (infeas_coord_norms_le w wStar).1 (Fin.last N)
      exact (hLp _ _ (Metric.mem_closedBall.2 (hxN.trans (Metric.mem_closedBall.1 hw)))
        (Metric.mem_closedBall_self hε0.le)).2.trans (by
          gcongr; exact norm_sub_rev (wStar.x _) _ ▸ hxN)) fun t ⟨C_next, hCn, hIH⟩ ↦ by
      obtain ⟨_, _, C_t, hCt, ht⟩ := infeas_stage_step_bounds P μ hP hdynStar hF hε0 hε1 hB0
        henv t hCn hIH; exact ⟨C_t, hCt, fun w hdyn hw ↦ (ht w hdyn hw).2.2.2⟩
  choose C_v hCv0 hCv using hV_all; choose D_t hDt0 _ _ hDt using fun t : Fin N ↦
    infeas_stage_step_bounds P μ hP hdynStar hF hε0 hε1 hB0 henv t (hCv0 t.succ) (hCv t.succ)
  refine ⟨∑ t : Fin N, D_t t, Finset.sum_nonneg fun t _ ↦ hDt0 t, fun t w hdyn hw ↦ ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := hDt t w hdyn hw; have hle := Finset.single_le_sum (fun s _ ↦ hDt0 s)
    (Finset.mem_univ t); exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩

end TaylorAndBackwardBounds

/-! ### 4. Forward State Induction and Theorem 3 -/

section ForwardConvergence

private lemma infeas_policy_diff_bound {d : ℕ} {vS v vp a : Fin d → ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {xS x xp : Fin n → ℝ} {B D K M r : ℝ} (hB0 : 0 ≤ B)
    (hM : D + (n : ℝ) * B * K ≤ M) (hvp : vp = v + (1 : ℝ) • a + G *ᵥ (xp - x))
    (htilde : ‖(vS - v) - (a + G *ᵥ (xS - x))‖ ≤ D * r ^ 2)
    (hx : ‖xS - xp‖ ≤ K * r ^ 2) (hG : ‖G‖ ≤ B) : ‖vp - vS‖ ≤ M * r ^ 2 := by
  rw [← neg_sub vS, norm_neg, show vS - vp = ((vS - v) - (a + G *ᵥ (xS - x))) + G *ᵥ (xS - xp) by
    rw [hvp, one_smul]; simp only [Matrix.mulVec_sub]; abel]
  grw [norm_add_le, htilde, norm_mulVec_le, hG, hx]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
private lemma infeas_forward_state_bound (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC3)
    {wStar : InfeasTuple n m l N} (hdynStar : P.IsDynamicallyFeasible wStar.x wStar.u)
    {εbar B D : ℝ} (hεbar_pos : 0 < εbar) (hεbar_le : εbar ≤ 1) (hB0 : 0 ≤ B)
    (hbeta : ∀ t : Fin N, ∀ w ∈ Metric.closedBall wStar εbar, ‖(P.infeasCoeffs μ w t).beta‖ ≤ B)
    (htilde : ∀ (t : Fin N) (w : InfeasTuple n m l N), P.IsDynamicallyFeasible w.x w.u →
      w ∈ Metric.closedBall wStar εbar → ‖(wStar.u t - w.u t) - ((P.infeasCoeffs μ w t).alpha +
        (P.infeasCoeffs μ w t).beta *ᵥ (wStar.x t.castSucc - w.x t.castSucc))‖ ≤
        D * ‖w - wStar‖ ^ 2) :
    ∃ K ≥ 0, ∃ ε₀ > 0, ε₀ ≤ εbar ∧ ∀ (t : Fin (N + 1)) (w : InfeasTuple n m l N),
      P.IsDynamicallyFeasible w.x w.u → w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε₀ →
      ‖wStar.x t - (P.infeasForwardPass μ w).x t‖ ≤ K * ‖w - wStar‖ ^ 2 := by
  have hind : ∀ t : Fin (N + 1), ∃ ε_t > 0, ε_t ≤ εbar ∧ ∃ K_t ≥ 0, ∀ w : InfeasTuple n m l N,
      P.IsDynamicallyFeasible w.x w.u → w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε_t →
      ‖wStar.x t - (P.infeasForwardPass μ w).x t‖ ≤ K_t * ‖w - wStar‖ ^ 2 := by
    refine fin_forward_induction (N := N) (⟨εbar, hεbar_pos, le_rfl, 0, le_rfl, fun w _ hx0 _ ↦
      by rw [(P.infeasForwardPass_eq μ w).1, hx0, sub_self, norm_zero, zero_mul]⟩) fun t ih ↦ ?_
    rcases ih with ⟨ε_t, hεt0, hεtbar, K_t, hKt0, hih⟩; let p₀ := (wStar.x t.castSucc, wStar.u t)
    obtain ⟨Lf, hLf0, hLf⟩ := vec_quad_taylor_bound hP.isC2.1 p₀ 1
    let M_xu : ℝ := max K_t (D + (n : ℝ) * B * K_t)
    have hMxu0 : 0 ≤ M_xu := le_trans hKt0 (le_max_left _ _)
    refine ⟨min ε_t (1 / (M_xu + 1)), lt_min hεt0 (by positivity),
      (min_le_left _ _).trans hεtbar, Lf * M_xu, by positivity, fun w hdyn hx0 hnorm ↦ ?_⟩
    have hw_ball : w ∈ Metric.closedBall wStar εbar :=
      Metric.mem_closedBall.2 (hnorm.trans ((min_le_left _ _).trans hεtbar))
    set wp := P.infeasForwardPass μ w; have hwp := P.infeasForwardPass_eq μ w
    have hx_t := hih w hdyn hx0 (hnorm.trans (min_le_left _ _))
    have hu_t : ‖wStar.u t - wp.u t‖ ≤ (D + (n : ℝ) * B * K_t) * ‖w - wStar‖ ^ 2 := by
      rw [← neg_sub (wp.u t), norm_neg]; exact infeas_policy_diff_bound hB0 le_rfl (by
        rw [hwp.2.1 t, infeasControlPolicy_eq]) (htilde t w hdyn hw_ball) hx_t (hbeta t w hw_ball)
    have hxu_t : ‖(wStar.x t.castSucc - wp.x t.castSucc, wStar.u t - wp.u t)‖ ≤
        M_xu * ‖w - wStar‖ ^ 2 := max_le (hx_t.trans (by gcongr; exact le_max_left _ _))
      (hu_t.trans (by gcongr; exact le_max_right _ _))
    have hp_mem : (wp.x t.castSucc, wp.u t) ∈ Metric.closedBall p₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      change ‖(wStar.x t.castSucc - wp.x t.castSucc, wStar.u t - wp.u t)‖ ≤ 1
      have h1 := hnorm.trans ((min_le_left _ _).trans (hεtbar.trans hεbar_le))
      have hsq1 : ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖ := by nlinarith [norm_nonneg (w - wStar)]
      grw [hxu_t, hsq1, hnorm.trans (min_le_right _ _)]
      rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨hf_lip, _⟩ := hLf (wp.x t.castSucc) (wStar.x t.castSucc) (wp.u t) (wStar.u t)
      hp_mem (Metric.mem_closedBall_self zero_le_one)
    rw [hdynStar t, hwp.2.2.2.2 t]
    exact hf_lip.trans ((mul_le_mul_of_nonneg_left hxu_t hLf0).trans_eq (by ring))
  choose ε_x hεx0 hεxbar K_x hKx0 hKx using hind
  refine ⟨∑ t : Fin (N + 1), K_x t, Finset.sum_nonneg fun t _ ↦ hKx0 t,
    Finset.univ.inf' Finset.univ_nonempty ε_x, (Finset.lt_inf'_iff _).2 fun t _ ↦ hεx0 t,
    (Finset.inf'_le ε_x (Finset.mem_univ 0)).trans (hεxbar 0), fun t w hdyn hx0 hw_norm ↦
      (hKx t w hdyn hx0 (hw_norm.trans (Finset.inf'_le ε_x (Finset.mem_univ t)))).trans <| by
        gcongr; exact Finset.single_le_sum (fun s _ ↦ hKx0 s) (Finset.mem_univ t)⟩

/-- **Theorem 3 (Local quadratic convergence of Infeasible-IPDDP, `\eqref{lem1:eq}`)**:
For $\mu > 0$, a $C^3$ optimal control problem, and a dual-feasible stationary point $w^\star$
($F(w^\star, \mu) = 0$) satisfying Assumption 2 (`SatisfiesAssumption2Infeas`), there exist
$M \ge 0$ and $\varepsilon > 0$ such that every dynamically feasible $w$ with $x_0 = x_0^\star$
and $\|w - w^\star\| \le \varepsilon$ produces a strictly dual feasible undamped iterate
$w^+ = \mathrm{infeasForwardPass}(P, \mu, w)$ satisfying $\|w^+ - w^\star\| \le M \|w - w^\star\|^2$
and strict contraction $\|w^+ - w^\star\| < \|w - w^\star\|$ whenever $w \ne w^\star$. -/
theorem infeasible_local_quadratic_convergence (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : InfeasTuple n m l N}
    (hwStar : P.IsDualFeasible wStar)
    (hF : P.infeasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Infeas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : InfeasTuple n m l N,
      P.IsDynamicallyFeasible w.x w.u →
      w.x 0 = wStar.x 0 →
      ‖w - wStar‖ ≤ ε →
      let wPlus := P.infeasForwardPass μ w
      P.IsStrictDualFeasible wPlus ∧
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
        (w ≠ wStar → ‖wPlus - wStar‖ < ‖w - wStar‖) := by
  obtain ⟨εbar, hεbar_pos, hεbar_le, B, hB, henv⟩ :=
    infeas_closedBall_env P μ hP.isC2 (P.isStrictDualFeasible_of_stationarity hμ hwStar hF) has
  obtain ⟨D, _, htilde⟩ := infeas_backward_quad_bounds P μ hP hwStar.2.2 hF hεbar_pos hεbar_le
    hB henv
  obtain ⟨K, hK, ε₀, hε₀_pos, hε₀_le, hfx⟩ := infeas_forward_state_bound P μ hP hwStar.2.2
    hεbar_pos hεbar_le hB (fun t w hw ↦ ((henv w hw).2.2.2.2 t).2.2.2.1)
    (fun t w hdyn hw ↦ (htilde t w hdyn hw).1)
  let M : ℝ := max K (D + (n : ℝ) * B * K); have hM : 0 ≤ M := le_trans hK (le_max_left _ _)
  let ε : ℝ := min ε₀ (min (εbar / (M + 1)) (1 / (2 * (M + 1))))
  refine ⟨M, hM, ε, lt_min hε₀_pos (lt_min (by positivity) (by positivity)),
    fun w hdyn hx0 hw_norm ↦ ?_⟩
  intro wPlus; have hw_ε0 : ‖w - wStar‖ ≤ ε₀ := hw_norm.trans (min_le_left _ _)
  have hw_ball : w ∈ Metric.closedBall wStar εbar :=
    Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hw_ε0.trans hε₀_le)
  have hwp := P.infeasForwardPass_eq μ w; have hDR : D + (n : ℝ) * B * K ≤ M := le_max_right _ _
  have hpol : ∀ t : Fin N, ‖wPlus.u t - wStar.u t‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
      ‖wPlus.s t - wStar.s t‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
      ‖wPlus.y t - wStar.y t‖ ≤ M * ‖w - wStar‖ ^ 2 := fun t ↦ by
    obtain ⟨hu, hs, hy⟩ := htilde t w hdyn hw_ball; have hx := hfx t.castSucc w hdyn hx0 hw_ε0
    obtain ⟨_, _, _, hb, ht, hz, _⟩ := (henv w hw_ball).2.2.2.2 t
    exact ⟨infeas_policy_diff_bound hB hDR (by rw [hwp.2.1 t, infeasControlPolicy_eq]) hu hx hb,
      infeas_policy_diff_bound hB hDR (by rw [hwp.2.2.1 t, infeasDualPolicy_eq]) hs hx ht,
      infeas_policy_diff_bound hB hDR (by rw [hwp.2.2.2.1 t, infeasSlackPolicy_eq]) hy hx hz⟩
  have hquad : ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := infeas_norm_le_of_coords
    (mul_nonneg hM (sq_nonneg _)) (fun t ↦ (norm_sub_rev (wPlus.x t) _ ▸ hfx t w hdyn hx0
      hw_ε0).trans (by gcongr; exact le_max_left _ _))
    (fun t ↦ (hpol t).1) (fun t ↦ (hpol t).2.1) (fun t ↦ (hpol t).2.2)
  have hwPlus_ball : wPlus ∈ Metric.closedBall wStar εbar := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hw1 : ‖w - wStar‖ ≤ 1 := hw_ε0.trans (hε₀_le.trans hεbar_le)
    have hsq1 : ‖w - wStar‖ ^ 2 ≤ ‖w - wStar‖ := by nlinarith [norm_nonneg (w - wStar)]
    grw [hquad, hsq1, hw_norm.trans ((min_le_right _ _).trans (min_le_left _ _))]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨⟨fun t ↦ ((henv wPlus hwPlus_ball).1 t).1, fun t ↦ ((henv wPlus hwPlus_ball).1 t).2,
    hwp.2.2.2.2⟩, hquad, fun hne ↦ infeas_strict_contract hM (norm_pos_iff.2 (sub_ne_zero.2 hne))
    hquad (mul_le_mul_of_nonneg_left (hw_norm.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hM)⟩

/-- **Theorem 3 (Strictly dual feasible iterate specialization, `\eqref{lem1:eq}`)**:
Specialization of `infeasible_local_quadratic_convergence` matching the paper statement for
strictly dual feasible iterates $w$ with $x_0 = x_0^\star$. -/
theorem infeasible_local_quadratic_convergence_of_strict (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : InfeasTuple n m l N}
    (hwStar : P.IsDualFeasible wStar)
    (hF : P.infeasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Infeas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : InfeasTuple n m l N,
      P.IsStrictDualFeasible w →
      w.x 0 = wStar.x 0 →
      ‖w - wStar‖ ≤ ε →
      let wPlus := P.infeasForwardPass μ w
      P.IsStrictDualFeasible wPlus ∧
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
        (w ≠ wStar → ‖wPlus - wStar‖ < ‖w - wStar‖) := by
  obtain ⟨M, hM, ε, hε, hconv⟩ := P.infeasible_local_quadratic_convergence hμ hP hwStar hF has
  exact ⟨M, hM, ε, hε, fun w hw ↦ hconv w hw.isDualFeasible.2.2⟩

/-- **Theorem 3 (Euclidean $L^2$-norm formulation)**:
Local quadratic convergence and strict contraction of `infeasForwardPass` in the Euclidean $L^2$
norm induced by `infeasToEuclidean n m l N`. -/
theorem infeasible_local_quadratic_convergence_l2 (P : OptimalControlProblem n m l N)
    {μ : ℝ} (hμ : 0 < μ) (hP : P.IsC3) {wStar : InfeasTuple n m l N}
    (hwStar : P.IsDualFeasible wStar)
    (hF : P.infeasStationarityMap μ wStar = 0)
    (has : P.SatisfiesAssumption2Infeas μ wStar) :
    ∃ M ≥ 0, ∃ ε > 0, ∀ w : InfeasTuple n m l N,
      P.IsDynamicallyFeasible w.x w.u →
      w.x 0 = wStar.x 0 →
      ‖infeasToEuclidean n m l N w - infeasToEuclidean n m l N wStar‖ ≤ ε →
      let wPlus := P.infeasForwardPass μ w
      P.IsStrictDualFeasible wPlus ∧
        ‖infeasToEuclidean n m l N wPlus - infeasToEuclidean n m l N wStar‖ ≤
          M * ‖infeasToEuclidean n m l N w - infeasToEuclidean n m l N wStar‖ ^ 2 ∧
        (w ≠ wStar →
          ‖infeasToEuclidean n m l N wPlus - infeasToEuclidean n m l N wStar‖ <
            ‖infeasToEuclidean n m l N w - infeasToEuclidean n m l N wStar‖) := by
  let φ := infeasToEuclidean n m l N
  obtain ⟨M₀, hM₀, ε₀, hε₀, hconv⟩ := P.infeasible_local_quadratic_convergence hμ hP hwStar hF has
  let M : ℝ := Real.sqrt (((N + 1) * n + N * m + N * l + N * l : ℕ) : ℝ) * M₀
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) hM₀
  refine ⟨M, hM, min ε₀ (1 / (2 * (M + 1))), lt_min hε₀ (by positivity), fun w hdyn hx0 hw_l2 ↦ ?_⟩
  intro wPlus; have hsup_le : ‖w - wStar‖ ≤ ‖φ w - φ wStar‖ :=
    map_sub φ w wStar ▸ norm_le_norm_infeasToEuclidean (w - wStar)
  obtain ⟨hstrict, hquad, _⟩ := hconv w hdyn hx0 (hsup_le.trans (hw_l2.trans (min_le_left _ _)))
  have hl2_quad : ‖φ wPlus - φ wStar‖ ≤ M * ‖φ w - φ wStar‖ ^ 2 := by
    rw [← map_sub]; grw [norm_infeasToEuclidean_le, hquad, hsup_le]
    exact le_of_eq (by dsimp [M]; ring)
  refine ⟨hstrict, hl2_quad, fun hne ↦ infeas_strict_contract hM (norm_pos_iff.2 fun h0 ↦ hne
    (φ.injective (sub_eq_zero.1 h0))) hl2_quad
    (mul_le_mul_of_nonneg_left (hw_l2.trans (min_le_right _ _)) hM)⟩

end ForwardConvergence

end OptimalControlProblem

end Papers.arxiv_2004_12710
