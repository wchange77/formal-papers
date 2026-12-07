module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.YoulaArchitecture
public import Papers.arxiv_2304_06193.AuxiliaryLemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 2: Converse Nonlinear Youla Parameterization (`arXiv:2304.06193v1`)

Formalizes `isLipschitzSystem_of_contractive_step`, `youlaParamOfController` (`𝒬_𝒦`),
**Theorem 2 (`thm_reverse` and `thm_reverse_lipschitzMaps`)** under Assumptions A2–A5 and
`IsInnovationInjection`, and the explicit scalar (`n = m = p = k = 1`) counterexample showing
Theorem 2 fails without `IsInnovationInjection`.
-/

public section

namespace Papers.arxiv_2304_06193

/-! ## General Contraction-to-Lipschitz Utility -/

private theorem truncNorm_le_piLp {n : ℕ} (z : Signal n) (N : ℕ)
    (w : PiLp 2 (fun _ : Fin (N + 1) => ℝ))
    (hw : ∀ t : Fin (N + 1), 0 ≤ w t ∧ ‖z t.val‖ ≤ w t) : truncNorm z N ≤ ‖w‖ := by
  rw [truncNorm_def, PiLp.norm_eq_of_L2, ← Fin.sum_univ_eq_sum_range (fun t => ‖z t‖ ^ 2) (N + 1)]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ => by
    simpa [Real.norm_eq_abs, sq_abs] using
      sq_le_sq' (by linarith [(hw t).1, norm_nonneg (z t.val)]) (hw t).2)
private theorem piLp_sq_le {N : ℕ} (f : Fin (N + 1) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ t : Fin (N + 1), (f t) ^ 2 ≤ B ^ 2) : ‖WithLp.toLp 2 f‖ ≤ B := by
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, sq_abs] using h)
private theorem piLp_shift_norm_le {n : ℕ} (z : Signal n) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ‖WithLp.toLp 2 (fun t : Fin (N + 1) => if 0 < t.val then c * ‖z (t.val - 1)‖ else 0)‖ ≤
      c * truncNorm z N := by
  refine piLp_sq_le _ (mul_nonneg hc (truncNorm_nonneg _ _)) ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false, ↓reduceIte, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Fin.val_succ, lt_add_iff_pos_left,
    Order.lt_add_one_iff, zero_le, add_tsub_cancel_right, zero_add, mul_pow, truncNorm_sq,
    ← Fin.sum_univ_eq_sum_range (fun t => ‖z t‖ ^ 2) (N + 1), Finset.mul_sum]
  rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) (sq_nonneg _))

/-- Any system with a strictly contractive Lipschitz state step `‖f(x₁,u₁) - f(x₂,u₂)‖ ≤
ρ ‖x₁ - x₂‖ + L_f ‖u₁ - u₂‖` (`0 ≤ ρ < 1`) and Lipschitz output `h` is Lipschitz with
transients (`IsLipschitzSystem`). -/
theorem isLipschitzSystem_of_contractive_step {n m p : ℕ} (T : System n m p)
    {ρ L_f L_h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hLf : 0 ≤ L_f) (hLh : 0 ≤ L_h)
    (hf : ∀ x₁ x₂ : Euc n, ∀ u₁ u₂ : Euc m,
      ‖T.f x₁ u₁ - T.f x₂ u₂‖ ≤ ρ * ‖x₁ - x₂‖ + L_f * ‖u₁ - u₂‖)
    (hh : ∀ x₁ x₂ : Euc n, ∀ u₁ u₂ : Euc m,
      ‖T.h x₁ u₁ - T.h x₂ u₂‖ ≤ L_h * (‖x₁ - x₂‖ + ‖u₁ - u₂‖)) :
    IsLipschitzSystem T := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  refine (isLipschitzSystem_def _).mpr ⟨max (L_h * (L_f / (1 - ρ) + 1)) 1,
    (isLipschitzSystemWith_def _ _).mpr ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun q => (L_h / (1 - ρ)) * ‖q.1 - q.2‖, fun _ _ => by positivity, fun u₁ u₂ x₀₁ x₀₂ N => ?_⟩⟩
  let x₁ := T.stateTraj x₀₁ u₁; let x₂ := T.stateTraj x₀₂ u₂
  let dx := x₁ - x₂; let du := u₁ - u₂
  have hS_b : truncNorm dx N ≤ (L_f / (1 - ρ)) * truncNorm du N + ‖x₀₁ - x₀₂‖ / (1 - ρ) := by
    let v₀ := WithLp.toLp 2 (fun t : Fin (N + 1) => if t.val = 0 then ‖x₀₁ - x₀₂‖ else 0)
    let v₁ := WithLp.toLp 2 (fun t : Fin (N + 1) => if 0 < t.val then ρ * ‖dx (t.val - 1)‖ else 0)
    let v₂ := WithLp.toLp 2 (fun t : Fin (N + 1) =>
      if 0 < t.val then L_f * ‖du (t.val - 1)‖ else 0)
    have hv₀ : ‖v₀‖ = ‖x₀₁ - x₀₂‖ := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]; simp [v₀, Real.sqrt_sq (norm_nonneg _)]
    have hS_step := truncNorm_le_piLp dx N (v₀ + v₁ + v₂) (fun t => ⟨by
      simpa [PiLp.add_apply] using add_nonneg (add_nonneg (by dsimp [v₀]; split_ifs <;> positivity)
        (by dsimp [v₁]; split_ifs <;> positivity)) (by dsimp [v₂]; split_ifs <;> positivity), by
      induction t using Fin.cases with
      | zero => simp [PiLp.add_apply, v₀, v₁, v₂, dx, x₁, x₂]
      | succ j =>
        simp only [PiLp.add_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel, zero_add, v₀, v₁, v₂]
        simpa [dx, du, x₁, x₂, System.stateTraj_succ] using hf _ _ _ _⟩)
    have hS_tri := le_trans hS_step (le_trans (norm_add_le _ _) (add_le_add
      (le_trans (norm_add_le v₀ v₁) (add_le_add hv₀.le (piLp_shift_norm_le dx N hρ₀)))
      (piLp_shift_norm_le du N hLf)))
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1ρ]; linarith
  let wx := WithLp.toLp 2 (fun t : Fin (N + 1) => L_h * ‖dx t.val‖)
  let wu := WithLp.toLp 2 (fun t : Fin (N + 1) => L_h * ‖du t.val‖)
  have hscale {q : ℕ} (z : Signal q) :
      ‖WithLp.toLp 2 (fun t : Fin (N + 1) => L_h * ‖z t.val‖)‖ ≤ L_h * truncNorm z N :=
    piLp_sq_le _ (mul_nonneg hLh (truncNorm_nonneg _ _)) (by
      rw [mul_pow, truncNorm_sq, ← Fin.sum_univ_eq_sum_range (fun t => ‖z t‖ ^ 2) (N + 1),
        Finset.mul_sum]; simp [mul_pow])
  have hy_step := le_trans (truncNorm_le_piLp (T.outputTraj x₀₁ u₁ - T.outputTraj x₀₂ u₂) N
    (wx + wu) (fun t => ⟨by
      simpa [PiLp.add_apply, wx, wu] using
        add_nonneg (mul_nonneg hLh (norm_nonneg _)) (mul_nonneg hLh (norm_nonneg _)), by
      simpa [PiLp.add_apply, wx, wu, dx, du, x₁, x₂, mul_add] using hh _ _ _ _⟩))
    (norm_add_le wx wu)
  linarith [hscale dx, hscale du, mul_le_mul_of_nonneg_left hS_b hLh,
    mul_le_mul_of_nonneg_right (le_max_left (L_h * (L_f / (1 - ρ) + 1)) 1) (truncNorm_nonneg du N),
    show L_h * ((L_f / (1 - ρ)) * truncNorm du N + ‖x₀₁ - x₀₂‖ / (1 - ρ)) +
      L_h * truncNorm du N =
      L_h * (L_f / (1 - ρ) + 1) * truncNorm du N + (L_h / (1 - ρ)) * ‖x₀₁ - x₀₂‖ from by ring]

/-! ## Construction of `𝒬_𝒦` and Theorem 2 (`thm:reverse`) -/

/-- Canonical Youla parameter `𝒬_𝒦` constructed from a base controller `Kb` and general dynamic
controller `K` (`proof.tex` lines 201–208). -/
@[expose] noncomputable def youlaParamOfController {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k) :
    YoulaParameter m p (n + k) where
  f_q q r y_tilde := let y := G.c (vecFst q) + y_tilde
    vecPair (Kb.f_o (vecFst q) (K.g (vecSnd q) y + r) y) (K.h (vecSnd q) y)
  h_q q _ y_tilde := K.g (vecSnd q) (G.c (vecFst q) + y_tilde) - Kb.k (vecFst q)

@[simp] theorem youlaParamOfController_f_q {n m p k : ℕ} (G : Plant n m p)
    (Kb : BaseController n m p) (K : Controller p m k) (q : Euc (n + k)) (r : Euc m)
    (y_tilde : Euc p) : (youlaParamOfController G Kb K).f_q q r y_tilde =
      vecPair (Kb.f_o (vecFst q) (K.g (vecSnd q) (G.c (vecFst q) + y_tilde) + r)
        (G.c (vecFst q) + y_tilde)) (K.h (vecSnd q) (G.c (vecFst q) + y_tilde)) := rfl
@[simp] theorem youlaParamOfController_h_q {n m p k : ℕ} (G : Plant n m p)
    (Kb : BaseController n m p) (K : Controller p m k) (q : Euc (n + k)) (r : Euc m)
    (y_tilde : Euc p) : (youlaParamOfController G Kb K).h_q q r y_tilde =
      K.g (vecSnd q) (G.c (vecFst q) + y_tilde) - Kb.k (vecFst q) := rfl

/-- Under A2 and `IsInnovationInjection`, `𝒬_𝒦` and `controllerDisturbedClosedLoopSystem G K`
share the same state trajectory on `(r, ỹ)` and `(r, Δf_o(ỹ), ỹ)`. -/
theorem youlaParamOfController_stateTraj_eq {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k)
    (hA2 : AssumptionA2 G Kb) (hInj : IsInnovationInjection G Kb)
    (x_hat₀ : Euc n) (phi₀ : Euc k) (r : Signal m) (y_tilde : Signal p) (t : ℕ) :
    (youlaParamOfController G Kb K).toSystem.stateTraj (vecPair x_hat₀ phi₀)
        (vecPairSignal r y_tilde) t =
      (controllerDisturbedClosedLoopSystem G K).stateTraj (vecPair x_hat₀ phi₀)
        (vecTripleSignal r (innovationGain G Kb ∘ y_tilde) y_tilde) t := by
  induction t with | zero => simp | succ t ih =>
    rw [System.stateTraj_succ, System.stateTraj_succ, ih]
    simp only [YoulaParameter.toSystem_f, vecPairSignal_apply, vecFst_vecPair, vecSnd_vecPair,
      youlaParamOfController_f_q, controllerDisturbedClosedLoopSystem_f, vecTripleSignal_apply,
      vecFst_vecTriple, vecSnd_vecTriple, Function.comp_apply]
    rw [Kb_f_o_eq_plant_add_innovationGain G Kb hA2 hInj]

/-- Under A2 and `IsInnovationInjection`, contracting disturbed closed loop implies contracting
`(youlaParamOfController G Kb K).toSystem`. -/
theorem youlaParamOfController_isContracting {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k)
    (hA2 : AssumptionA2 G Kb) (hInj : IsInnovationInjection G Kb)
    (hK_contr : IsContracting (controllerDisturbedClosedLoopSystem G K)) :
    IsContracting (youlaParamOfController G Kb K).toSystem := by
  rw [isContracting_iff_step] at hK_contr ⊢
  rcases hK_contr with ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, hstep⟩
  refine ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, fun q₁ q₂ ry => ?_⟩
  let w := vecTriple (vecFst ry) (innovationGain G Kb (vecSnd ry)) (vecSnd ry)
  have hfeq (q : Euc (n + k)) : (youlaParamOfController G Kb K).toSystem.f q ry =
      (controllerDisturbedClosedLoopSystem G K).f q w := by
    simp only [YoulaParameter.toSystem_f, youlaParamOfController_f_q,
      controllerDisturbedClosedLoopSystem_f, w, vecFst_vecTriple, vecSnd_vecTriple,
      vecFst_vecPair, vecSnd_vecPair]; rw [Kb_f_o_eq_plant_add_innovationGain G Kb hA2 hInj]
  rw [hfeq q₁, hfeq q₂]; exact hstep q₁ q₂ w

/-- Under A2, A4, and `IsInnovationInjection`, Lipschitz disturbed closed loop implies Lipschitz
`(youlaParamOfController G Kb K).toSystem`. -/
theorem youlaParamOfController_isLipschitzSystem {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k)
    (hA2 : AssumptionA2 G Kb) (hA4 : AssumptionA4 G Kb) (hInj : IsInnovationInjection G Kb)
    (hK_lip : IsLipschitzSystem (controllerDisturbedClosedLoopSystem G K)) :
    IsLipschitzSystem (youlaParamOfController G Kb K).toSystem := by
  obtain ⟨L_k, hLk⟩ := (isLipschitzMap_def _).mp ((assumptionA4_def _ _).mp hA4).2.2.2.1
  obtain ⟨L_d, hLd⟩ := (isLipschitzMap_def _).mp (innovationGain_isLipschitz G Kb hA4)
  obtain ⟨γ_K, hγK⟩ := (isLipschitzSystem_def _).mp hK_lip
  obtain ⟨hγK_p, κ_K, hκK_nn, hlip_K⟩ := (isLipschitzSystemWith_def _ _).mp hγK
  have hLk_p := ((isLipschitzMapWith_def _ _).mp hLk).1
  have hLd_p := ((isLipschitzMapWith_def _ _).mp hLd).1
  refine (isLipschitzSystem_def _).mpr ⟨(1 + L_k) * γ_K * (2 + L_d),
    (isLipschitzSystemWith_def _ _).mpr ⟨by positivity, fun q => (1 + L_k) * κ_K q,
      fun q₁ q₂ => mul_nonneg (by positivity) (hκK_nn q₁ q₂), fun ry₁ ry₂ q₀₁ q₀₂ N => ?_⟩⟩
  let g := innovationGain G Kb
  let rOf (ry : Signal (m + p)) : Signal m := fun t => vecFst (ry t)
  let yOf (ry : Signal (m + p)) : Signal p := fun t => vecSnd (ry t)
  let wOf (ry : Signal (m + p)) := vecTripleSignal (rOf ry) (g ∘ yOf ry) (yOf ry)
  have hq (ry : Signal (m + p)) (q₀ : Euc (n + k)) (t : ℕ) :
      (youlaParamOfController G Kb K).toSystem.stateTraj q₀ ry t =
        (controllerDisturbedClosedLoopSystem G K).stateTraj q₀ (wOf ry) t := by
    have hry : ry = vecPairSignal (rOf ry) (yOf ry) := by funext s; simp [rOf, yOf]
    conv_lhs => rw [hry, ← vecPair_vecFst_vecSnd q₀]
    conv_rhs => rw [← vecPair_vecFst_vecSnd q₀]
    exact youlaParamOfController_stateTraj_eq G Kb K hA2 hInj _ _ _ _ t
  let z₁ := (controllerDisturbedClosedLoopSystem G K).outputTraj q₀₁ (wOf ry₁)
  let z₂ := (controllerDisturbedClosedLoopSystem G K).outputTraj q₀₂ (wOf ry₂)
  have hzu : truncNorm ((youlaParamOfController G Kb K).toSystem.outputTraj q₀₁ ry₁ -
      (youlaParamOfController G Kb K).toSystem.outputTraj q₀₂ ry₂) N ≤
      (1 + L_k) * truncNorm (z₁ - z₂) N := by
    have heq : (youlaParamOfController G Kb K).toSystem.outputTraj q₀₁ ry₁ -
        (youlaParamOfController G Kb K).toSystem.outputTraj q₀₂ ry₂ =
        (fun t => vecSnd ((z₁ - z₂) t)) +
          (fun t => Kb.k (vecFst (z₂ t)) - Kb.k (vecFst (z₁ t))) := by
      funext t; simp only [Pi.sub_apply, Pi.add_apply, System.outputTraj_apply,
        YoulaParameter.toSystem_h, youlaParamOfController_h_q, z₁, z₂,
        controllerDisturbedClosedLoopSystem_h, vecSnd_sub, vecFst_vecPair, vecSnd_vecPair,
        hq ry₁ q₀₁ t, hq ry₂ q₀₂ t, wOf, rOf, yOf, vecTripleSignal_apply, vecSnd_vecTriple]; abel
    have h1 := truncNorm_comp_lipschitz_le hLk (fun t => vecFst (z₂ t)) (fun t => vecFst (z₁ t)) N
    rw [show (fun t => vecFst (z₂ t)) - (fun t => vecFst (z₁ t)) =
      -(fun t => vecFst ((z₁ - z₂) t)) from by funext t; simp, truncNorm_neg] at h1
    rw [heq]; refine le_trans (truncNorm_add_le _ _ N) ?_
    linarith [truncNorm_vecSnd_le (z₁ - z₂) N,
      mul_le_mul_of_nonneg_left (truncNorm_vecFst_le (z₁ - z₂) N) hLk_p.le]
  have hw_in : truncNorm (wOf ry₁ - wOf ry₂) N ≤ (2 + L_d) * truncNorm (ry₁ - ry₂) N := by
    let dg := fun t => g (yOf ry₁ t) - g (yOf ry₂ t)
    rw [show wOf ry₁ - wOf ry₂ = vecPairSignal (vecPairSignal (rOf (ry₁ - ry₂)) dg)
        (yOf (ry₁ - ry₂)) from by funext t; simp [wOf, rOf, yOf, dg, vecTriple_def, ← vecPair_sub]]
    have hld := truncNorm_comp_lipschitz_le hLd (yOf ry₁) (yOf ry₂) N
    rw [show yOf ry₁ - yOf ry₂ = yOf (ry₁ - ry₂) from by funext t; simp [yOf]] at hld
    linarith [truncNorm_vecPairSignal_le_add (vecPairSignal (rOf (ry₁ - ry₂)) dg)
        (yOf (ry₁ - ry₂)) N, truncNorm_vecPairSignal_le_add (rOf (ry₁ - ry₂)) dg N,
      truncNorm_vecFst_le (ry₁ - ry₂) N, truncNorm_vecSnd_le (ry₁ - ry₂) N,
      mul_le_mul_of_nonneg_left (truncNorm_vecSnd_le (ry₁ - ry₂) N) hLd_p.le]
  nlinarith [hzu, hw_in, hLk_p, hγK_p,
    le_trans (hlip_K (wOf ry₁) (wOf ry₂) q₀₁ q₀₂ N)
      (add_le_add (mul_le_mul_of_nonneg_left hw_in hγK_p.le) le_rfl)]

/-- `youlaParamOfController G Kb K` represents `K` in the sense of `ControllerRepresents`. -/
theorem controllerRepresents_youlaParamOfController {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k) :
    ControllerRepresents G Kb K (youlaParamOfController G Kb K) := by
  rw [controllerRepresents_def]; intro x_hat₀ phi₀; refine ⟨vecPair x_hat₀ phi₀, ?_, ?_⟩
  · intro r y t; let Q := youlaParamOfController G Kb K
    have hst (s : ℕ) :
        let st := (youlaControllerSystem G Kb Q).stateTraj
          (vecPair x_hat₀ (vecPair x_hat₀ phi₀)) (vecPairSignal r y) s
        vecSnd st = vecPair (vecFst st) (K.toSystem.stateTraj phi₀ y s) := by
      induction s with | zero => simp | succ s ih =>
        simp [System.stateTraj_succ, youlaControllerSystem_f, ih, Q, add_sub_cancel]
    simp [System.outputTraj_apply, youlaControllerSystem_h, hst t, Q, add_sub_cancel]
  · intro x₀ r d_x d_y t; let Q := youlaParamOfController G Kb K; let w := vecTripleSignal r d_x d_y
    have hst (s : ℕ) :
        let st := (youlaDisturbedClosedLoopSystem G Kb Q).stateTraj
          (vecTriple x₀ x_hat₀ (vecPair x_hat₀ phi₀)) w s
        let cs := (controllerDisturbedClosedLoopSystem G K).stateTraj (vecPair x₀ phi₀) w s
        vecFst (vecFst st) = vecFst cs ∧ vecSnd st = vecPair (vecSnd (vecFst st)) (vecSnd cs) := by
      induction s with | zero => simp | succ s ih =>
        simp [System.stateTraj_succ, youlaDisturbedClosedLoopSystem_f,
          controllerDisturbedClosedLoopSystem_f, ih.1, ih.2, Q, w, add_sub_cancel]
    have ht := hst t; dsimp only [Q, w] at ht
    simp [System.outputTraj_apply, youlaDisturbedClosedLoopSystem_h,
      controllerDisturbedClosedLoopSystem_h, ht.1, ht.2]

/-- **Theorem 2 (`thm:reverse`)**: Under Assumptions A2 and A4 and `IsInnovationInjection`
(generalizing away Assumptions A3 and A5, which are needed only when chaining back into Theorem 1),
any controller `K` forming a contracting and Lipschitz disturbed closed loop with `𝒢_d` can be
represented by a contracting and Lipschitz Youla parameter `𝒬`. -/
theorem thm_reverse {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k)
    (hA2 : AssumptionA2 G Kb) (hA4 : AssumptionA4 G Kb) (hInj : IsInnovationInjection G Kb)
    (hK_contr : IsContracting (controllerDisturbedClosedLoopSystem G K))
    (hK_lip : IsLipschitzSystem (controllerDisturbedClosedLoopSystem G K)) :
    ∃ (q : ℕ) (Q : YoulaParameter m p q),
      IsContracting Q.toSystem ∧ IsLipschitzSystem Q.toSystem ∧ ControllerRepresents G Kb K Q :=
  ⟨n + k, youlaParamOfController G Kb K,
    youlaParamOfController_isContracting G Kb K hA2 hInj hK_contr,
    youlaParamOfController_isLipschitzSystem G Kb K hA2 hA4 hInj hK_lip,
    controllerRepresents_youlaParamOfController G Kb K⟩

private theorem norm_triple_le {α β γ : Type*} [SeminormedAddGroup α] [SeminormedAddGroup β]
    [SeminormedAddGroup γ] (a b : α × β × γ) :
    ‖a.1 - b.1‖ ≤ ‖a - b‖ ∧ ‖a.2.1 - b.2.1‖ ≤ ‖a - b‖ ∧ ‖a.2.2 - b.2.2‖ ≤ ‖a - b‖ :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩
private theorem isLipschitzMap_of_norm {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {f : α → β} (L : ℝ) (hL : 0 < L)
    (hf : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖) : IsLipschitzMap f :=
  (isLipschitzMap_def _).mpr ⟨L, (isLipschitzMapWith_def _ _).mpr ⟨hL, hf⟩⟩
/-- If `K.h` and `K.g` are globally Lipschitz, `(youlaParamOfController G Kb K).IsLipschitzMaps`
holds under Assumption A4. -/
theorem thm_reverse_lipschitzMaps {n m p k : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (K : Controller p m k) (hA4 : AssumptionA4 G Kb)
    (hKh : IsLipschitzMap (fun py : Euc k × Euc p => K.h py.1 py.2))
    (hKg : IsLipschitzMap (fun py : Euc k × Euc p => K.g py.1 py.2)) :
    (youlaParamOfController G Kb K).IsLipschitzMaps := by
  rw [assumptionA4_def] at hA4
  obtain ⟨L_c, hLc⟩ := (isLipschitzMap_def _).mp hA4.2.1
  obtain ⟨hLc_p, hLc_w⟩ := (isLipschitzMapWith_def _ _).mp hLc
  obtain ⟨L_fo, hLfo⟩ := (isLipschitzMap_def _).mp hA4.2.2.1
  obtain ⟨hLfo_p, hLfo_w⟩ := (isLipschitzMapWith_def _ _).mp hLfo
  obtain ⟨L_k, hLk⟩ := (isLipschitzMap_def _).mp hA4.2.2.2.1
  obtain ⟨hLk_p, hLk_w⟩ := (isLipschitzMapWith_def _ _).mp hLk
  obtain ⟨L_Kh, hLKh⟩ := (isLipschitzMap_def _).mp hKh
  obtain ⟨L_Kg, hLKg⟩ := (isLipschitzMap_def _).mp hKg
  have hLKg_p := ((isLipschitzMapWith_def _ _).mp hLKg).1
  have hLKh_p := ((isLipschitzMapWith_def _ _).mp hLKh).1
  let yOf (a : Euc (n + k) × Euc m × Euc p) : Euc p := G.c (vecFst a.1) + a.2.2
  have hfst (a b : Euc (n + k) × Euc m × Euc p) : ‖vecFst a.1 - vecFst b.1‖ ≤ ‖a - b‖ :=
    vecFst_sub a.1 b.1 ▸ le_trans (norm_vecFst_le _) (norm_triple_le a b).1
  have hsnd (a b : Euc (n + k) × Euc m × Euc p) : ‖vecSnd a.1 - vecSnd b.1‖ ≤ ‖a - b‖ :=
    vecSnd_sub a.1 b.1 ▸ le_trans (norm_vecSnd_le _) (norm_triple_le a b).1
  have hy_b (a b : Euc (n + k) × Euc m × Euc p) : ‖yOf a - yOf b‖ ≤ (L_c + 1) * ‖a - b‖ := by
    rw [show yOf a - yOf b = (G.c (vecFst a.1) - G.c (vecFst b.1)) + (a.2.2 - b.2.2) from by
      dsimp [yOf]; abel]
    linarith [norm_add_le (G.c (vecFst a.1) - G.c (vecFst b.1)) (a.2.2 - b.2.2),
      hLc_w (vecFst a.1) (vecFst b.1), mul_le_mul_of_nonneg_left (hfst a b) hLc_p.le,
      (norm_triple_le a b).2.2]
  have hKmap {q : ℕ} {F : Euc k → Euc p → Euc q} {L : ℝ}
      (hF : IsLipschitzMapWith L (fun py : Euc k × Euc p => F py.1 py.2))
      (a b : Euc (n + k) × Euc m × Euc p) :
      ‖F (vecSnd a.1) (yOf a) - F (vecSnd b.1) (yOf b)‖ ≤ L * (L_c + 2) * ‖a - b‖ := by
    nlinarith [norm_map2_sub_le_add hF (vecSnd a.1) (vecSnd b.1) (yOf a) (yOf b),
      hsnd a b, hy_b a b, ((isLipschitzMapWith_def _ _).mp hF).1]
  rw [YoulaParameter.isLipschitzMaps_def]
  let C := L_Kg * (L_c + 2) + L_c + 1
  have hC_lc : L_c + 1 ≤ C := by dsimp [C]; linarith [mul_pos hLKg_p (by linarith : 0 < L_c + 2)]
  refine ⟨isLipschitzMap_of_norm (L_fo * C + L_Kh * (L_c + 2)) (by positivity) (fun a b => ?_),
    isLipschitzMap_of_norm (L_Kg * (L_c + 2) + L_k) (by positivity) (fun a b => ?_)⟩
  · let g₁ := K.g (vecSnd a.1) (yOf a); let g₂ := K.g (vecSnd b.1) (yOf b)
    have hu_sum : ‖(g₁ + a.2.1) - (g₂ + b.2.1)‖ ≤ C * ‖a - b‖ := by
      rw [show (g₁ + a.2.1) - (g₂ + b.2.1) = (g₁ - g₂) + (a.2.1 - b.2.1) from by abel]; dsimp [C]
      nlinarith [norm_add_le (g₁ - g₂) (a.2.1 - b.2.1), hKmap hLKg a b,
        (norm_triple_le a b).2.1, norm_nonneg (a - b)]
    have hfo_f := le_trans (hLfo_w (vecFst a.1, g₁ + a.2.1, yOf a) (vecFst b.1, g₂ + b.2.1, yOf b))
      (mul_le_mul_of_nonneg_left (max_le (le_trans (hfst a b)
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
        (max_le hu_sum (le_trans (hy_b a b) (mul_le_mul_of_nonneg_right hC_lc (norm_nonneg _)))))
        hLfo_p.le)
    simp only [youlaParamOfController_f_q, ← vecPair_sub]
    refine le_trans (norm_vecPair_le_add _ _) ?_; linarith [hfo_f, hKmap hLKh a b]
  · simp only [youlaParamOfController_h_q]
    let g₁ := K.g (vecSnd a.1) (yOf a); let g₂ := K.g (vecSnd b.1) (yOf b)
    rw [show (g₁ - Kb.k (vecFst a.1)) - (g₂ - Kb.k (vecFst b.1)) =
      (g₁ - g₂) - (Kb.k (vecFst a.1) - Kb.k (vecFst b.1)) from by abel]
    refine le_trans (norm_sub_le _ _) ?_; linarith [hKmap hLKg a b,
      le_trans (hLk_w (vecFst a.1) (vecFst b.1)) (mul_le_mul_of_nonneg_left (hfst a b) hLk_p.le)]

/-! ## Counterexample to Unguarded Theorem 2 (Without `IsInnovationInjection`) -/

/-- Embed a scalar `x : ℝ` as a vector in `Euc 1`. -/
@[expose] noncomputable def scalarVec (x : ℝ) : Euc 1 := EuclideanSpace.single 0 x
theorem scalarVec_def (x : ℝ) : scalarVec x = EuclideanSpace.single 0 x := rfl
@[simp] theorem scalarVec_zero : scalarVec 0 = 0 := by simp [scalarVec_def]
theorem scalarVec_add (x y : ℝ) : scalarVec (x + y) = scalarVec x + scalarVec y := by
  simp [scalarVec_def, PiLp.single_add]
theorem scalarVec_sub (x y : ℝ) : scalarVec (x - y) = scalarVec x - scalarVec y := by
  simp [scalarVec_def, PiLp.single_sub]
theorem scalarVec_smul (c x : ℝ) : scalarVec (c * x) = c • scalarVec x := by
  ext i; fin_cases i; simp [scalarVec_def]
@[simp] theorem scalarVec_apply (x : ℝ) : scalarVec x 0 = x := by simp [scalarVec_def]
@[simp] theorem norm_scalarVec (x : ℝ) : ‖scalarVec x‖ = |x| := by
  rw [PiLp.norm_eq_of_L2]; simp [scalarVec_def, Real.sqrt_sq_eq_abs]
theorem eq_scalarVec (v : Euc 1) : v = scalarVec (v 0) := by
  ext i; fin_cases i; simp [scalarVec_def]
private theorem norm_scalar_sin_sub_le {c : ℝ} (hc : 0 ≤ c) (u v : Euc 1) :
    ‖scalarVec (c * Real.sin (u 0)) - scalarVec (c * Real.sin (v 0))‖ ≤ c * ‖u - v‖ := by
  rw [← scalarVec_sub, ← mul_sub, norm_scalarVec, abs_mul, abs_of_nonneg hc,
    ← show |u 0 - v 0| = ‖u - v‖ by conv_rhs => rw [eq_scalarVec (u - v)]; simp]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (u 0) (v 0)) hc
private theorem euc_fst_add_snd_sq_le {a b : ℕ} (s : Euc (a + b)) :
    (‖vecFst s‖ + ‖vecSnd s‖) ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
  rw [norm_sq_eq_vecFst_add_vecSnd s]; nlinarith [sq_nonneg (‖vecFst s‖ - ‖vecSnd s‖)]
private theorem norm_sq_le_of_le {E : Type*} [SeminormedAddGroup E] {u : E} {r : ℝ}
    (h : ‖u‖ ≤ r) : ‖u‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) h
private theorem isContracting_of_norm_sq_step {n m p : ℕ} (T : System n m p) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (h : ∀ x₁ x₂ u, ‖T.f x₁ u - T.f x₂ u‖ ^ 2 ≤ α * ‖x₁ - x₂‖ ^ 2) :
    IsContracting T :=
  (isContracting_iff_step T).mpr ⟨fun p => ‖p.1 - p.2‖ ^ 2, 1, 1, α,
    (contDiff_fst.sub contDiff_snd).norm_sq ℝ, zero_lt_one, le_rfl, hα₀, hα₁, fun _ _ => by simp, h⟩
/-- Counterexample plant `x_{t+1} = ū_t`, `y_t = x_t`. -/
noncomputable def cePlant : Plant 1 1 1 where f _ u_bar := u_bar; c x := x
/-- Counterexample base controller `f_o(x̂, ū, y) = ū + (3/5)(sin y - sin x̂)`, `k(x̂) = 0`. -/
noncomputable def ceKb : BaseController 1 1 1 where
  f_o x_hat u_bar y := u_bar + scalarVec ((3 / 5 : ℝ) * (Real.sin (y 0) - Real.sin (x_hat 0)))
  k _ := 0
/-- Counterexample controller `ϕ_{t+1} = 0`, `u_t = (1/10) sin y_t`. -/
noncomputable def ceController : Controller 1 1 1 where
  h _ _ := 0; g _ y := scalarVec ((1 / 10 : ℝ) * Real.sin (y 0))

private theorem norm_ceKb_sub_le (x₁ x₂ u₁ u₂ y₁ y₂ : Euc 1) :
    ‖ceKb.f_o x₁ u₁ y₁ - ceKb.f_o x₂ u₂ y₂‖ ≤
      ‖u₁ - u₂‖ + (3 / 5 : ℝ) * (‖y₁ - y₂‖ + ‖x₁ - x₂‖) := by
  dsimp [ceKb]
  let sy := scalarVec ((3 / 5 : ℝ) * Real.sin (y₁ 0)) - scalarVec ((3 / 5 : ℝ) * Real.sin (y₂ 0))
  let sx := scalarVec ((3 / 5 : ℝ) * Real.sin (x₁ 0)) - scalarVec ((3 / 5 : ℝ) * Real.sin (x₂ 0))
  rw [show (u₁ + scalarVec ((3 / 5 : ℝ) * (Real.sin (y₁ 0) - Real.sin (x₁ 0)))) -
      (u₂ + scalarVec ((3 / 5 : ℝ) * (Real.sin (y₂ 0) - Real.sin (x₂ 0)))) =
      (u₁ - u₂) + sy - sx from by dsimp [sy, sx]; simp only [mul_sub, scalarVec_sub]; abel]
  linarith [norm_sub_le ((u₁ - u₂) + sy) sx, norm_add_le (u₁ - u₂) sy,
    norm_scalar_sin_sub_le (by norm_num : (0 : ℝ) ≤ 3 / 5) y₁ y₂,
    norm_scalar_sin_sub_le (by norm_num : (0 : ℝ) ≤ 3 / 5) x₁ x₂]
private theorem norm_w_fst_le {a b c : ℕ} (w₁ w₂ : Euc (a + b + c)) :
    ‖vecFst (vecFst w₁) - vecFst (vecFst w₂)‖ ≤ ‖w₁ - w₂‖ := by
  rw [← vecFst_sub, ← vecFst_sub]; exact le_trans (norm_vecFst_le _) (norm_vecFst_le _)
private theorem norm_w_mid_le {a b c : ℕ} (w₁ w₂ : Euc (a + b + c)) :
    ‖vecSnd (vecFst w₁) - vecSnd (vecFst w₂)‖ ≤ ‖w₁ - w₂‖ := by
  rw [← vecSnd_sub, ← vecFst_sub]; exact le_trans (norm_vecSnd_le _) (norm_vecFst_le _)
private theorem norm_ce_y_sub_le (s₁ s₂ : Euc (1 + 1)) (w₁ w₂ : Euc (1 + 1 + 1)) :
    ‖(vecFst s₁ + vecSnd w₁) - (vecFst s₂ + vecSnd w₂)‖ ≤ ‖vecFst (s₁ - s₂)‖ + ‖w₁ - w₂‖ := by
  rw [show (vecFst s₁ + vecSnd w₁) - (vecFst s₂ + vecSnd w₂) =
    vecFst (s₁ - s₂) + vecSnd (w₁ - w₂) from by rw [vecFst_sub, vecSnd_sub]; abel]
  exact le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_vecSnd_le _))
private theorem norm_ceController_g_sub_le (s₁ s₂ : Euc (1 + 1)) (w₁ w₂ : Euc (1 + 1 + 1)) :
    ‖ceController.g (vecSnd s₁) (vecFst s₁ + vecSnd w₁) -
      ceController.g (vecSnd s₂) (vecFst s₂ + vecSnd w₂)‖ ≤
    (1 / 10 : ℝ) * (‖vecFst (s₁ - s₂)‖ + ‖w₁ - w₂‖) :=
  le_trans (norm_scalar_sin_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 10) _ _)
    (mul_le_mul_of_nonneg_left (norm_ce_y_sub_le s₁ s₂ w₁ w₂) (by norm_num))

theorem ce_A2 : AssumptionA2 cePlant ceKb :=
  (assumptionA2_def _ _).mpr (fun _ _ => by simp [cePlant, ceKb])
theorem ce_A3 : AssumptionA3 ceKb := by
  rw [assumptionA3_def]; constructor
  · refine (isContracting_iff_step _).mpr ⟨fun p => @inner ℝ (Euc 1) _ (p.1 - p.2) (p.1 - p.2),
      1, 1, 9 / 25, (contDiff_fst.sub contDiff_snd).inner ℝ (contDiff_fst.sub contDiff_snd),
      zero_lt_one, le_rfl, by norm_num, by norm_num, fun _ _ => by simp, fun x₁ x₂ uy => ?_⟩
    simp only [real_inner_self_eq_norm_sq, BaseController.observerSystem_f]
    have hle := norm_ceKb_sub_le x₁ x₂ (vecFst uy) (vecFst uy) (vecSnd uy) (vecSnd uy)
    rw [sub_self, norm_zero, sub_self, norm_zero, zero_add, zero_add] at hle
    nlinarith [norm_sq_le_of_le hle]
  · refine isLipschitzSystem_of_contractive_step ceKb.observerSystem (ρ := 3 / 5) (L_f := 8 / 5)
      (L_h := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x₁ x₂ uy₁ uy₂ => ?_)
      (fun _ _ uy₁ uy₂ => by simp [norm_nonneg (uy₁ - uy₂)])
    rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
    linarith [norm_ceKb_sub_le x₁ x₂ (vecFst uy₁) (vecFst uy₂) (vecSnd uy₁) (vecSnd uy₂),
      vecFst_sub uy₁ uy₂ ▸ norm_vecFst_le _, vecSnd_sub uy₁ uy₂ ▸ norm_vecSnd_le _]
theorem ce_A4 : AssumptionA4 cePlant ceKb :=
  (assumptionA4_def _ _).mpr ⟨isLipschitzMap_of_norm 1 zero_lt_one (fun a b => by
      simp only [cePlant, one_mul]; exact le_max_right _ _),
    isLipschitzMap_of_norm 1 zero_lt_one (fun a b => by simp [cePlant]),
    isLipschitzMap_of_norm (11 / 5) (by norm_num) (fun a b => by
      linarith [norm_ceKb_sub_le a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2,
        (norm_triple_le a b).1, (norm_triple_le a b).2.1, (norm_triple_le a b).2.2]),
    isLipschitzMap_of_norm 1 zero_lt_one (fun a b => by simp [ceKb]), fun _ => contDiff_const⟩
theorem ce_A5 : AssumptionA5 cePlant ceKb := by
  rw [assumptionA5_def]; constructor
  · refine isContracting_of_norm_sq_step (disturbedBaseClosedLoopSystem cePlant ceKb)
      (18 / 25) (by norm_num) (by norm_num) (fun s₁ s₂ w => ?_)
    rw [disturbedBaseClosedLoopSystem_f, disturbedBaseClosedLoopSystem_f, ← vecPair_sub,
      norm_vecPair_sq]
    have hle := norm_ceKb_sub_le (vecSnd s₁) (vecSnd s₂) (vecFst (vecFst w)) (vecFst (vecFst w))
      (vecFst s₁ + vecSnd w) (vecFst s₂ + vecSnd w)
    simp only [cePlant, ceKb, zero_add, sub_self, norm_zero, sq, zero_mul] at hle ⊢
    rw [show ‖(vecFst s₁ + vecSnd w) - (vecFst s₂ + vecSnd w)‖ = ‖vecFst (s₁ - s₂)‖ from by
      rw [vecFst_sub]; congr 1; abel, ← vecSnd_sub] at hle
    nlinarith [norm_sq_le_of_le hle, euc_fst_add_snd_sq_le (s₁ - s₂)]
  · refine isLipschitzSystem_of_contractive_step (disturbedBaseClosedLoopSystem cePlant ceKb)
      (ρ := 9 / 10) (L_f := 4) (L_h := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s₁ s₂ w₁ w₂ => ?_) (fun s₁ s₂ _ _ => ?_)
    · rw [disturbedBaseClosedLoopSystem_f, disturbedBaseClosedLoopSystem_f, ← vecPair_sub]
      refine le_trans (norm_vecPair_le_add _ _) ?_
      have hle := norm_ceKb_sub_le (vecSnd s₁) (vecSnd s₂) (vecFst (vecFst w₁))
        (vecFst (vecFst w₂)) (vecFst s₁ + vecSnd w₁) (vecFst s₂ + vecSnd w₂)
      simp only [cePlant, ceKb, zero_add] at hle ⊢
      have hu : ‖(vecFst (vecFst w₁) + vecSnd (vecFst w₁)) -
          (vecFst (vecFst w₂) + vecSnd (vecFst w₂))‖ ≤ 2 * ‖w₁ - w₂‖ := by
        rw [show (vecFst (vecFst w₁) + vecSnd (vecFst w₁)) -
          (vecFst (vecFst w₂) + vecSnd (vecFst w₂)) = (vecFst (vecFst w₁) - vecFst (vecFst w₂)) +
          (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)) from by abel]
        refine le_trans (norm_add_le _ _) ?_; linarith [norm_w_fst_le w₁ w₂, norm_w_mid_le w₁ w₂]
      rw [← vecSnd_sub] at hle
      nlinarith [euc_fst_add_snd_sq_le (s₁ - s₂), norm_nonneg (vecFst (s₁ - s₂)),
        norm_nonneg (vecSnd (s₁ - s₂)), norm_nonneg (s₁ - s₂), norm_ce_y_sub_le s₁ s₂ w₁ w₂,
        norm_w_fst_le w₁ w₂, norm_nonneg (w₁ - w₂)]
    · simp only [disturbedBaseClosedLoopSystem_h, ceKb, ← vecPair_sub, sub_self,
        norm_vecPair_zero_right, one_mul]; rw [← vecFst_sub]
      exact le_trans (norm_vecFst_le _) (le_add_of_nonneg_right (norm_nonneg _))
theorem ce_K_contr_lip :
    IsContracting (controllerDisturbedClosedLoopSystem cePlant ceController) ∧
    IsLipschitzSystem (controllerDisturbedClosedLoopSystem cePlant ceController) := by
  constructor
  · refine isContracting_of_norm_sq_step (controllerDisturbedClosedLoopSystem cePlant ceController)
      (1 / 100) (by norm_num) (by norm_num) (fun s₁ s₂ w => ?_)
    rw [controllerDisturbedClosedLoopSystem_f, controllerDisturbedClosedLoopSystem_f,
      ← vecPair_sub, norm_vecPair_sq]
    have h1 := norm_ceController_g_sub_le s₁ s₂ w w; rw [sub_self, norm_zero, add_zero] at h1
    have hle := le_trans h1 (mul_le_mul_of_nonneg_left (norm_vecFst_le _) (by norm_num))
    simp only [cePlant, ceController, sub_self, norm_zero, sq, zero_mul, add_zero] at hle ⊢
    rw [show (scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₁ + vecSnd w) 0)) +
          vecFst (vecFst w) + vecSnd (vecFst w)) -
        (scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₂ + vecSnd w) 0)) +
          vecFst (vecFst w) + vecSnd (vecFst w)) =
        scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₁ + vecSnd w) 0)) -
          scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₂ + vecSnd w) 0)) from by abel]
    nlinarith [norm_sq_le_of_le hle]
  · refine isLipschitzSystem_of_contractive_step
      (controllerDisturbedClosedLoopSystem cePlant ceController) (ρ := 1 / 10) (L_f := 3)
      (L_h := 11 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun s₁ s₂ w₁ w₂ => ?_) (fun s₁ s₂ w₁ w₂ => ?_)
    · rw [controllerDisturbedClosedLoopSystem_f, controllerDisturbedClosedLoopSystem_f,
        ← vecPair_sub]; refine le_trans (norm_vecPair_le_add _ _) ?_
      have hg := norm_ceController_g_sub_le s₁ s₂ w₁ w₂
      simp only [cePlant, ceController, sub_self, norm_zero, add_zero] at hg ⊢
      let g₁ := scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₁ + vecSnd w₁) 0))
      let g₂ := scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst s₂ + vecSnd w₂) 0))
      rw [show (g₁ + vecFst (vecFst w₁) + vecSnd (vecFst w₁)) -
          (g₂ + vecFst (vecFst w₂) + vecSnd (vecFst w₂)) = (g₁ - g₂) +
          (vecFst (vecFst w₁) - vecFst (vecFst w₂)) +
          (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)) from by dsimp [g₁, g₂]; abel]
      refine le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
      linarith [norm_vecFst_le (s₁ - s₂), norm_w_fst_le w₁ w₂, norm_w_mid_le w₁ w₂,
        norm_nonneg (w₁ - w₂)]
    · rw [controllerDisturbedClosedLoopSystem_h, controllerDisturbedClosedLoopSystem_h,
        ← vecPair_sub]; refine le_trans (norm_vecPair_le_add _ _) ?_; simp only [cePlant]
      have hf1 : ‖vecFst s₁ - vecFst s₂‖ ≤ ‖s₁ - s₂‖ := vecFst_sub s₁ s₂ ▸ norm_vecFst_le _
      linarith [norm_ceController_g_sub_le s₁ s₂ w₁ w₂, norm_vecFst_le (s₁ - s₂),
        norm_nonneg (w₁ - w₂)]
private theorem exists_ce_cycle_root :
    ∃ x_star : ℝ, 0 < x_star ∧ (13 / 10 : ℝ) * Real.sin x_star = x_star := by
  let F : ℝ → ℝ := fun x => (13 / 10 : ℝ) * Real.sin x - x
  have hlo : F (Real.pi / 2) ≤ 0 := by
    dsimp [F]; rw [Real.sin_pi_div_two]; linarith [Real.pi_gt_three]
  have hhi : 0 ≤ F (Real.pi / 3) := by
    dsimp [F]; rw [Real.sin_pi_div_three]
    have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.pi_lt_d2]
  obtain ⟨x_star, hx_mem, hx_eq⟩ := intermediate_value_Icc'
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi / 2)
    ((continuous_const.mul Real.continuous_sin).sub continuous_id).continuousOn ⟨hlo, hhi⟩
  exact ⟨x_star, lt_of_lt_of_le (by positivity [Real.pi_pos]) hx_mem.1, sub_eq_zero.mp hx_eq⟩
private theorem sin_neg_one_pow (k : ℕ) (x : ℝ) :
    Real.sin ((-1 : ℝ) ^ k * x) = (-1 : ℝ) ^ k * Real.sin x := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', neg_one_mul, neg_mul, Real.sin_neg, ih]; ring
private theorem abs_neg_one_pow_mul (k : ℕ) {x : ℝ} (hx : 0 < x) : |(-1 : ℝ) ^ k * x| = x := by
  simp [abs_mul, abs_of_pos hx]
private theorem ce_cycle_alg {x_star : ℝ} (h : (13 / 10 : ℝ) * Real.sin x_star = x_star) (t : ℕ) :
    (7 / 10 : ℝ) * Real.sin ((-1 : ℝ) ^ t * x_star + Real.pi) -
      (3 / 5 : ℝ) * Real.sin ((-1 : ℝ) ^ t * x_star) = (-1 : ℝ) ^ (t + 1) * x_star := by
  rw [Real.sin_add_pi, sin_neg_one_pow, show (7 / 10 : ℝ) * -((-1 : ℝ) ^ t * Real.sin x_star) -
    (3 / 5 : ℝ) * ((-1 : ℝ) ^ t * Real.sin x_star) =
    -((-1 : ℝ) ^ t * ((13 / 10 : ℝ) * Real.sin x_star)) from by ring, h, pow_succ']; ring
private noncomputable def ceCtrlState {q : ℕ} (Q : YoulaParameter 1 1 q)
    (q₀ : Euc q) (r yt : Signal 1) : ℕ → Euc (1 + q)
  | 0 => vecPair 0 q₀
  | t + 1 =>
    let st := ceCtrlState Q q₀ r yt t
    (youlaControllerSystem cePlant ceKb Q).f st (vecPair (r t) (vecFst st + yt t))
theorem ce_no_lipschitz_youla_represents :
    ¬ ∃ (q : ℕ) (Q : YoulaParameter 1 1 q),
      IsLipschitzSystem Q.toSystem ∧ ControllerRepresents cePlant ceKb ceController Q := by
  rintro ⟨q, Q, hQ_lip, hRep⟩
  obtain ⟨x_star, hx_pos, hx_root⟩ := exists_ce_cycle_root
  rw [controllerRepresents_def] at hRep; obtain ⟨q₀, hctrl, _⟩ := hRep 0 0
  obtain ⟨γ, hγ⟩ := (isLipschitzSystem_def _).mp hQ_lip
  obtain ⟨hγ_pos, κ, hκ_nn, hlip⟩ := (isLipschitzSystemWith_def _ _).mp hγ
  let st := ceCtrlState Q q₀
  have hq_st (r yt : Signal 1) (t : ℕ) :
      vecSnd (st r yt t) = Q.toSystem.stateTraj q₀ (vecPairSignal r yt) t := by
    induction t with | zero => simp [st, ceCtrlState] | succ t ih =>
      dsimp [st]; rw [ceCtrlState, System.stateTraj_succ, youlaControllerSystem_f, vecSnd_vecPair,
        vecFst_vecPair, vecSnd_vecPair, YoulaParameter.toSystem_f, vecPairSignal_apply,
        vecFst_vecPair, vecSnd_vecPair, ih]; simp [cePlant]
  have hout (r yt : Signal 1) (t : ℕ) : Q.h_q (vecSnd (st r yt t)) (r t) (yt t) =
      scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst (st r yt t) + yt t) 0)) := by
    have htraj (s : ℕ) : (youlaControllerSystem cePlant ceKb Q).stateTraj (vecPair 0 q₀)
        (vecPairSignal r (fun k => vecFst (st r yt k) + yt k)) s = st r yt s := by
      induction s with | zero => simp [st, ceCtrlState] | succ s ih =>
        rw [System.stateTraj_succ, ih, vecPairSignal_apply]; rfl
    have h1 := hctrl r (fun s => vecFst (st r yt s) + yt s) t
    rw [System.outputTraj_apply, System.outputTraj_apply, htraj t, youlaControllerSystem_h,
      vecPairSignal_apply, vecFst_vecPair, vecSnd_vecPair] at h1
    simpa [cePlant, ceKb, Controller.toSystem_h, ceController] using h1
  have hstep (r yt : Signal 1) (t : ℕ) : vecFst (st r yt (t + 1)) = r t +
      scalarVec ((7 / 10 : ℝ) * Real.sin (vecFst (st r yt t) 0 + yt t 0) -
        (3 / 5 : ℝ) * Real.sin (vecFst (st r yt t) 0)) := by
    dsimp [st]; rw [ceCtrlState, youlaControllerSystem_f, vecFst_vecPair, vecFst_vecPair,
      vecSnd_vecPair]
    change ceKb.f_o (vecFst (st r yt t)) (0 + Q.h_q _ (r t) (vecFst _ + yt t - vecFst _) + r t)
      (vecFst _ + yt t) = _
    rw [zero_add, add_sub_cancel_left, hout r yt t]; dsimp [ceKb]
    rw [add_comm (scalarVec _) (r t), add_assoc, ← scalarVec_add]; congr 2; ring
  let yt : Signal 1 := fun t => if t = 0 then 0 else scalarVec Real.pi
  let r₁ : Signal 1 := fun t => if t = 0 then scalarVec x_star else 0; let r₂ : Signal 1 := 0
  have hx₂ (t : ℕ) : vecFst (st r₂ yt t) = 0 := by
    induction t with | zero => simp [st, ceCtrlState] | succ t ih =>
      rw [hstep r₂ yt t, ih]; dsimp [r₂, yt]; split_ifs <;> simp [Real.sin_pi]
  have hx₁ (k : ℕ) : vecFst (st r₁ yt (k + 1)) = scalarVec ((-1 : ℝ) ^ k * x_star) := by
    induction k with | zero => rw [hstep r₁ yt 0]; simp [st, ceCtrlState, r₁, yt] | succ k ih =>
      rw [hstep r₁ yt (k + 1), ih, show yt (k + 1) = scalarVec Real.pi from by simp [yt],
        show r₁ (k + 1) = 0 from by simp [r₁], zero_add, scalarVec_apply, scalarVec_apply]
      congr 1; exact ce_cycle_alg hx_root k
  let u₁ := Q.toSystem.outputTraj q₀ (vecPairSignal r₁ yt)
  let u₂ := Q.toSystem.outputTraj q₀ (vecPairSignal r₂ yt)
  have hu_diff (N : ℕ) : truncNorm (u₁ - u₂) N = Real.sqrt N * (x_star / 13) := by
    have hu_eq (r : Signal 1) (t : ℕ) : Q.toSystem.outputTraj q₀ (vecPairSignal r yt) t =
        scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst (st r yt t) + yt t) 0)) := by
      simp [System.outputTraj_apply, YoulaParameter.toSystem_h, ← hq_st r yt t, hout r yt t]
    have hu₂ (t : ℕ) : u₂ t = 0 := by
      dsimp [u₂]; rw [hu_eq r₂ t, hx₂ t]; dsimp [yt]; split_ifs <;> simp [Real.sin_pi]
    have hsin : Real.sin x_star = 10 / 13 * x_star := by linarith
    have hterm : ∀ k ∈ Finset.range N, ‖(u₁ - u₂) (k + 1)‖ ^ 2 = (x_star / 13) ^ 2 := fun k _ => by
      rw [Pi.sub_apply, hu₂ (k + 1), sub_zero]; dsimp [u₁]; rw [hu_eq r₁ (k + 1), hx₁ k,
        show yt (k + 1) = scalarVec Real.pi from by simp [yt], ← scalarVec_add,
        scalarVec_apply, Real.sin_add_pi, sin_neg_one_pow, hsin, norm_scalarVec,
        show (1 / 10 : ℝ) * -((-1 : ℝ) ^ k * (10 / 13 * x_star)) =
          (-1 : ℝ) ^ (k + 1) * (x_star / 13) from by rw [pow_succ']; ring,
        abs_neg_one_pow_mul _ (by linarith)]
    rw [truncNorm_def, Finset.sum_range_succ', show ‖(u₁ - u₂) 0‖ ^ 2 = 0 from by
      rw [Pi.sub_apply, hu₂ 0, sub_zero]; dsimp [u₁]; rw [hu_eq r₁ 0]; simp [st, ceCtrlState, yt],
      add_zero, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by linarith)]
  have hin_diff (N : ℕ) : truncNorm (vecPairSignal r₁ yt - vecPairSignal r₂ yt) N = x_star := by
    rw [truncNorm_def, Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by
      simp [Pi.sub_apply, r₁, r₂]), zero_add, Pi.sub_apply, vecPairSignal_apply,
      vecPairSignal_apply, norm_vecPair_sub_same_right, Real.sqrt_sq (norm_nonneg _)]
    simp [r₁, r₂, abs_of_pos hx_pos]
  let B := γ * x_star + κ (q₀, q₀); obtain ⟨N, hN⟩ := exists_nat_gt ((B / (x_star / 13)) ^ 2 + 1)
  have hsqrt : B / (x_star / 13) < Real.sqrt N := by
    rw [← Real.sqrt_sq (div_nonneg (add_nonneg (mul_nonneg hγ_pos.le hx_pos.le) (hκ_nn q₀ q₀))
      (by linarith))]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hbound := hlip (vecPairSignal r₁ yt) (vecPairSignal r₂ yt) q₀ q₀ N
  rw [hu_diff N, hin_diff N] at hbound
  exact not_lt_of_ge hbound ((div_lt_iff₀ (by linarith : 0 < x_star / 13)).mp hsqrt)
theorem ce_Q_K_not_contracting_not_lipschitz :
    ¬ IsContracting (youlaParamOfController cePlant ceKb ceController).toSystem ∧
    ¬ IsLipschitzSystem (youlaParamOfController cePlant ceKb ceController).toSystem := by
  let Q := youlaParamOfController cePlant ceKb ceController
  refine ⟨fun hcontr => ?_, fun hlip => ce_no_lipschitz_youla_represents
    ⟨1 + 1, Q, hlip, controllerRepresents_youlaParamOfController _ _ _⟩⟩
  obtain ⟨x_star, hx_pos, hx_root⟩ := exists_ce_cycle_root
  obtain ⟨β, σ, hβ, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hcontr
  let u_c : Signal (1 + 1) := fun _ => vecPair 0 (scalarVec Real.pi)
  let q₀ : Euc (1 + 1) := vecPair (scalarVec x_star) 0
  have hst0 (t : ℕ) : Q.toSystem.stateTraj 0 u_c t = 0 := by
    induction t with | zero => simp | succ t ih =>
      rw [System.stateTraj_succ, ih]; simp [Q, u_c, cePlant, ceKb, ceController, Real.sin_pi]
  have hst_c (t : ℕ) : Q.toSystem.stateTraj q₀ u_c t =
      vecPair (scalarVec ((-1 : ℝ) ^ t * x_star)) 0 := by
    induction t with | zero => simp [q₀] | succ t ih =>
      rw [System.stateTraj_succ, ih]
      simp only [Q, YoulaParameter.toSystem_f, youlaParamOfController_f_q, u_c, vecFst_vecPair,
        vecSnd_vecPair, cePlant, ceKb, ceController, add_zero, PiLp.add_apply, scalarVec_apply]
      congr 1; rw [← scalarVec_add]; congr 1
      rw [Real.sin_add_pi, sin_neg_one_pow]
      rw [show (1 / 10 : ℝ) * -((-1 : ℝ) ^ t * Real.sin x_star) +
          (3 / 5 : ℝ) * (-((-1 : ℝ) ^ t * Real.sin x_star) - (-1 : ℝ) ^ t * Real.sin x_star) =
        -((-1 : ℝ) ^ t * ((13 / 10 : ℝ) * Real.sin x_star)) from by ring, hx_root, pow_succ']; ring
  have hlim : Filter.Tendsto (fun t : ℕ => β * σ ^ t * ‖q₀‖) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ₀ hσ₁).const_mul β).mul_const ‖q₀‖
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hx_pos)).exists
  have hbound := hunif u_c q₀ 0 t
  rw [hst0 t, hst_c t, sub_zero, sub_zero, norm_vecPair_zero_right, norm_scalarVec,
    abs_neg_one_pow_mul t hx_pos] at hbound; exact not_lt_of_ge hbound ht

/-- Assumption A1 holds for `(cePlant, ceKb)` (immediately implied by `ce_A5`). -/
theorem ce_A1 : AssumptionA1 cePlant ceKb :=
  assumptionA5_implies_assumptionA1 cePlant ceKb ce_A5

/-- The counterexample controller maps `ceController.h` and `ceController.g` are globally
Lipschitz (satisfying the strongest reading of Assumption A4 for `𝒦`). -/
theorem ce_K_maps_lipschitz :
    IsLipschitzMap (fun py : Euc 1 × Euc 1 => ceController.h py.1 py.2) ∧
    IsLipschitzMap (fun py : Euc 1 × Euc 1 => ceController.g py.1 py.2) := by
  refine ⟨isLipschitzMap_of_norm 1 zero_lt_one (fun a b => by simp [ceController]),
    isLipschitzMap_of_norm (1 / 10) (by norm_num) (fun a b => ?_)⟩
  dsimp [ceController]
  exact le_trans (norm_scalar_sin_sub_le (by norm_num) a.2 b.2)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

private noncomputable def cePlantRefSeq (r y : Signal 1) : Signal 1
  | 0 => 0
  | t + 1 => scalarVec ((1 / 10 : ℝ) * Real.sin (y t 0)) + r t

/-- **Closed-loop-only counterexample to unguarded Theorem 2 (`thm:reverse`)**:
Even if one drops open-loop controller equivalence on `youlaControllerSystem` and requires only
that the disturbed closed-loop system `(r, d_x, d_y) ↦ z = (x, u)` of `(cePlant, ceKb, Q)` matches
that of `(cePlant, ceController)`, no Lipschitz Youla parameter `Q` can represent `ceController`. -/
theorem ce_no_lipschitz_youla_closed_loop :
    ¬ ∃ (q : ℕ) (Q : YoulaParameter 1 1 q),
      IsLipschitzSystem Q.toSystem ∧
      ∀ (x_hat₀ phi₀ : Euc 1), ∃ q₀ : Euc q,
        ∀ (x₀ : Euc 1) (r d_x d_y : Signal 1) (t : ℕ),
          (youlaDisturbedClosedLoopSystem cePlant ceKb Q).outputTraj
              (vecTriple x₀ x_hat₀ q₀) (vecTripleSignal r d_x d_y) t =
            (controllerDisturbedClosedLoopSystem cePlant ceController).outputTraj
              (vecPair x₀ phi₀) (vecTripleSignal r d_x d_y) t := by
  rintro ⟨q, Q, hQ_lip, hCL⟩
  refine ce_no_lipschitz_youla_represents ⟨q, Q, hQ_lip, ?_⟩
  rw [controllerRepresents_def]
  intro x_hat₀ phi₀
  obtain ⟨q₀, hq₀⟩ := hCL x_hat₀ phi₀
  refine ⟨q₀, fun r y t => ?_, hq₀⟩
  let xSeq : Signal 1 := cePlantRefSeq r y
  let dy : Signal 1 := fun s => y s - xSeq s
  let w : Signal (1 + 1 + 1) := vecTripleSignal r 0 dy
  let st : ℕ → Euc (1 + 1 + q) :=
    (youlaDisturbedClosedLoopSystem cePlant ceKb Q).stateTraj (vecTriple 0 x_hat₀ q₀) w
  let cs : ℕ → Euc (1 + 1) :=
    (controllerDisturbedClosedLoopSystem cePlant ceController).stateTraj (vecPair 0 phi₀) w
  have hcs_x : ∀ s : ℕ, vecFst (cs s) = xSeq s := by
    intro s
    induction s with
    | zero => simp [cs, xSeq, cePlantRefSeq]
    | succ s ih =>
      dsimp only [cs] at ih ⊢
      rw [System.stateTraj_succ, controllerDisturbedClosedLoopSystem_f, vecFst_vecPair]
      simp only [w, vecTripleSignal_apply, vecFst_vecTriple, vecSnd_vecTriple,
        vecFst_vecPair, vecSnd_vecPair, Pi.zero_apply, add_zero]
      rw [ih]
      simp [cePlant, ceController, dy, xSeq, cePlantRefSeq]
  have hout_eq : ∀ s : ℕ,
      vecPair (vecFst (vecFst (st s)))
        (ceKb.k (vecSnd (vecFst (st s))) + Q.h_q (vecSnd (st s)) (r s)
          (cePlant.c (vecFst (vecFst (st s))) + dy s - cePlant.c (vecSnd (vecFst (st s))))) =
        vecPair (xSeq s) (scalarVec ((1 / 10 : ℝ) * Real.sin (y s 0))) := by
    intro s
    have h1 := hq₀ 0 r 0 dy s
    rw [System.outputTraj_apply, System.outputTraj_apply, youlaDisturbedClosedLoopSystem_h,
      controllerDisturbedClosedLoopSystem_h] at h1
    simp only [vecTripleSignal_apply, vecFst_vecTriple, vecSnd_vecTriple, vecFst_vecPair] at h1
    change vecPair (vecFst (vecFst (st s)))
      (ceKb.k (vecSnd (vecFst (st s))) + Q.h_q (vecSnd (st s)) (r s)
        (cePlant.c (vecFst (vecFst (st s))) + dy s - cePlant.c (vecSnd (vecFst (st s))))) =
      vecPair (vecFst (cs s))
        (ceController.g (vecSnd (cs s)) (cePlant.c (vecFst (cs s)) + dy s)) at h1
    rw [hcs_x s] at h1
    have hy_rhs : cePlant.c (xSeq s) + dy s = y s := by simp [cePlant, dy]
    rw [hy_rhs] at h1
    simpa [ceController] using h1
  have hst_x (s : ℕ) : vecFst (vecFst (st s)) = xSeq s := by
    have h := congrArg vecFst (hout_eq s)
    simpa using h
  have hst_ctrl (s : ℕ) :
      vecPair (vecSnd (vecFst (st s))) (vecSnd (st s)) =
        (youlaControllerSystem cePlant ceKb Q).stateTraj (vecPair x_hat₀ q₀)
          (vecPairSignal r y) s := by
    induction s with
    | zero => simp [st]
    | succ s ih =>
      have hfst : vecSnd (vecFst (st s)) =
          vecFst ((youlaControllerSystem cePlant ceKb Q).stateTraj (vecPair x_hat₀ q₀)
            (vecPairSignal r y) s) := by
        simpa using congrArg vecFst ih
      have hsnd : vecSnd (st s) =
          vecSnd ((youlaControllerSystem cePlant ceKb Q).stateTraj (vecPair x_hat₀ q₀)
            (vecPairSignal r y) s) := by
        simpa using congrArg vecSnd ih
      have hy_eq : cePlant.c (vecFst (vecFst (st s))) + dy s = y s := by
        rw [hst_x s]; simp [cePlant, dy]
      dsimp only [st] at hfst hsnd hy_eq ⊢
      rw [System.stateTraj_succ, System.stateTraj_succ, youlaDisturbedClosedLoopSystem_f,
        youlaControllerSystem_f]
      simp only [w, vecTripleSignal_apply, vecFst_vecTriple, vecSnd_vecTriple,
        vecPairSignal_apply, vecFst_vecPair, vecSnd_vecPair]
      rw [hy_eq, hfst, hsnd]
  have hu_eq := congrArg vecSnd (hout_eq t)
  simp only [vecSnd_vecPair] at hu_eq
  have hy_eq : cePlant.c (vecFst (vecFst (st t))) + dy t = y t := by
    rw [hst_x t]; simp [cePlant, dy]
  rw [hy_eq] at hu_eq
  rw [System.outputTraj_apply, System.outputTraj_apply, youlaControllerSystem_h,
    Controller.toSystem_h, vecPairSignal_apply, vecFst_vecPair, vecSnd_vecPair,
    ← hst_ctrl t, vecFst_vecPair, vecSnd_vecPair]
  simpa [ceController] using hu_eq

/-- **Packaged counterexample to unguarded Theorem 2 (`thm:reverse`, `main.tex:305–311`)**:
The scalar triple `(cePlant, ceKb, ceController)` simultaneously satisfies Assumptions A1–A5,
smoothness and global Lipschitz continuity of `ceController.h, ceController.g`, and disturbed
closed-loop contraction and Lipschitz stability of `(cePlant, ceController)`, while
(i) the paper's canonical `𝒬_𝒦` is neither contracting nor Lipschitz, and
(ii) no Lipschitz Youla parameter `𝒬` of any state dimension `q` can represent `ceController`
either in open-loop/closed-loop (`ControllerRepresents`) or even in disturbed closed-loop alone. -/
theorem thm_reverse_counterexample :
    AssumptionA1 cePlant ceKb ∧
    AssumptionA2 cePlant ceKb ∧
    AssumptionA3 ceKb ∧
    AssumptionA4 cePlant ceKb ∧
    AssumptionA5 cePlant ceKb ∧
    IsContracting (controllerDisturbedClosedLoopSystem cePlant ceController) ∧
    IsLipschitzSystem (controllerDisturbedClosedLoopSystem cePlant ceController) ∧
    IsLipschitzMap (fun py : Euc 1 × Euc 1 => ceController.h py.1 py.2) ∧
    IsLipschitzMap (fun py : Euc 1 × Euc 1 => ceController.g py.1 py.2) ∧
    ¬ IsContracting (youlaParamOfController cePlant ceKb ceController).toSystem ∧
    ¬ IsLipschitzSystem (youlaParamOfController cePlant ceKb ceController).toSystem ∧
    (¬ ∃ (q : ℕ) (Q : YoulaParameter 1 1 q),
      IsLipschitzSystem Q.toSystem ∧
      ∀ (x_hat₀ phi₀ : Euc 1), ∃ q₀ : Euc q,
        ∀ (x₀ : Euc 1) (r d_x d_y : Signal 1) (t : ℕ),
          (youlaDisturbedClosedLoopSystem cePlant ceKb Q).outputTraj
              (vecTriple x₀ x_hat₀ q₀) (vecTripleSignal r d_x d_y) t =
            (controllerDisturbedClosedLoopSystem cePlant ceController).outputTraj
              (vecPair x₀ phi₀) (vecTripleSignal r d_x d_y) t) :=
  ⟨ce_A1, ce_A2, ce_A3, ce_A4, ce_A5, ce_K_contr_lip.1, ce_K_contr_lip.2,
   ce_K_maps_lipschitz.1, ce_K_maps_lipschitz.2,
   ce_Q_K_not_contracting_not_lipschitz.1, ce_Q_K_not_contracting_not_lipschitz.2,
   ce_no_lipschitz_youla_closed_loop⟩

end Papers.arxiv_2304_06193
