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

public import Papers.arxiv_2304_06193.DisturbanceCounterexample
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Non-Degenerate Partially-Observed Nonlinear Witnesses (`arXiv:2304.06193v1`)

Constructs a concrete 2-state partially-observed nonlinear dynamical system
(`n = 2 = 1 + 1, m = 1, p = 1, q = 1, k = 1`) with trigonometric coupling `sin`, nonlinear
innovation-injection observer `witnessKb`, dynamic nonlinear Youla parameter `witnessQ`, and
dynamic nonlinear output-feedback controller `witnessController`, proving under standard Lean axioms
that every hypothesis of **Theorem 1 (`thm_forward`)** and **Theorem 2 (`thm_reverse`)** is jointly
inhabited (`witness_thm_forward_inhabited`, `witness_thm_reverse_inhabited`).
-/

public section

namespace Papers.arxiv_2304_06193

private theorem norm_sq_le_of_norm_le {E : Type*} [SeminormedAddGroup E] {u : E} {r : ℝ}
    (h : ‖u‖ ≤ r) : ‖u‖ ^ 2 ≤ r ^ 2 :=
  sq_le_sq' (by linarith [norm_nonneg u]) h

private theorem norm_triple_proj {α β γ : Type*} [SeminormedAddGroup α] [SeminormedAddGroup β]
    [SeminormedAddGroup γ] (a b : α × β × γ) :
    ‖a.1 - b.1‖ ≤ ‖a - b‖ ∧ ‖a.2.1 - b.2.1‖ ≤ ‖a - b‖ ∧ ‖a.2.2 - b.2.2‖ ≤ ‖a - b‖ :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

private theorem euc_sum_sq_le {a b : ℕ} (s : Euc (a + b)) :
    (‖vecFst s‖ + ‖vecSnd s‖) ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
  rw [norm_sq_eq_vecFst_add_vecSnd s]; nlinarith [sq_nonneg (‖vecFst s‖ - ‖vecSnd s‖)]

private theorem euc_sum_le {a b : ℕ} (s : Euc (a + b)) :
    ‖vecFst s‖ + ‖vecSnd s‖ ≤ (3 / 2 : ℝ) * ‖s‖ := by
  have h1 := euc_sum_sq_le s
  have h2 : 2 * ‖s‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖s‖) ^ 2 := by nlinarith [sq_nonneg ‖s‖]
  nlinarith [norm_nonneg (vecFst s), norm_nonneg (vecSnd s), norm_nonneg s]

private theorem norm_w_fst {a b c : ℕ} (w₁ w₂ : Euc (a + b + c)) :
    ‖vecFst (vecFst w₁) - vecFst (vecFst w₂)‖ ≤ ‖w₁ - w₂‖ := by
  rw [← vecFst_sub, ← vecFst_sub]; exact le_trans (norm_vecFst_le _) (norm_vecFst_le _)

private theorem norm_w_mid {a b c : ℕ} (w₁ w₂ : Euc (a + b + c)) :
    ‖vecSnd (vecFst w₁) - vecSnd (vecFst w₂)‖ ≤ ‖w₁ - w₂‖ := by
  rw [← vecSnd_sub, ← vecFst_sub]; exact le_trans (norm_vecSnd_le _) (norm_vecFst_le _)

private theorem norm_w_snd {a b c : ℕ} (w₁ w₂ : Euc (a + b + c)) :
    ‖vecSnd w₁ - vecSnd w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [← vecSnd_sub]; exact norm_vecSnd_le _

/-! ## Concrete 2-State Partially-Observed Nonlinear System (`n = 2, m = p = k = q = 1`) -/

/-- 2-state partially-observed nonlinear plant (`n = 2 = 1 + 1, m = 1, p = 1`):
`x_{t+1, 0} = (1/10) sin(x_{t, 0}) + (1/20) x_{t, 1} + ū_t`,
`x_{t+1, 1} = (1/10) x_{t, 1} + (1/20) sin(x_{t, 0})`, with partial measurement `y_t = x_{t, 0}`. -/
noncomputable def witnessPlant : Plant (1 + 1) 1 1 where
  f x u_bar :=
    vecPair (scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst x) 0)) + (1 / 20 : ℝ) • vecSnd x + u_bar)
      ((1 / 10 : ℝ) • vecSnd x + scalarVec ((1 / 20 : ℝ) * Real.sin ((vecFst x) 0)))
  c x := vecFst x

/-- Nonlinear innovation-injection observer and stabilizing state feedback (`n = 2, m = p = 1`):
`f_o(x̂, ū, y) = f(x̂, ū) + ((1/10)(y - x̂_0), (1/20) sin(y - x̂_0))` and `k(x̂) = -(1/20) x̂_0`. -/
noncomputable def witnessKb : BaseController (1 + 1) 1 1 where
  f_o x_hat u_bar y :=
    witnessPlant.f x_hat u_bar +
      vecPair ((1 / 10 : ℝ) • (y - vecFst x_hat))
        (scalarVec ((1 / 20 : ℝ) * Real.sin ((y - vecFst x_hat) 0)))
  k x_hat := (-1 / 20 : ℝ) • vecFst x_hat

/-- Dynamic nonlinear Youla parameter (`m = 1, p = 1, q = 1`):
`q_{t+1} = (1/4) sin(q_t) + (1/4) r_t + (1/4) ỹ_t`, `ũ_t = (1/4) q_t + (1/4) sin(ỹ_t)`. -/
noncomputable def witnessQ : YoulaParameter 1 1 1 where
  f_q q r y_tilde :=
    scalarVec ((1 / 4 : ℝ) * Real.sin (q 0)) + (1 / 4 : ℝ) • r + (1 / 4 : ℝ) • y_tilde
  h_q q _ y_tilde :=
    (1 / 4 : ℝ) • q + scalarVec ((1 / 4 : ℝ) * Real.sin (y_tilde 0))

/-- Dynamic nonlinear output-feedback controller (`p = 1, m = 1, k = 1`):
`ϕ_{t+1} = (1/5) ϕ_t + (1/5) sin(y_t)`, `u_t = (1/10) ϕ_t + (1/10) sin(y_t)`. -/
noncomputable def witnessController : Controller 1 1 1 where
  h phi y := (1 / 5 : ℝ) • phi + scalarVec ((1 / 5 : ℝ) * Real.sin (y 0))
  g phi y := (1 / 10 : ℝ) • phi + scalarVec ((1 / 10 : ℝ) * Real.sin (y 0))

private theorem norm_smul_euc_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (v : Euc d) :
    ‖c • v‖ ≤ c * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem witnessPlant_f_sub_le (x₁ x₂ : Euc (1 + 1)) (u₁ u₂ : Euc 1) :
    ‖witnessPlant.f x₁ u₁ - witnessPlant.f x₂ u₂‖ ≤
      (3 / 10 : ℝ) * ‖x₁ - x₂‖ + ‖u₁ - u₂‖ := by
  dsimp only [witnessPlant]
  rw [← vecPair_sub]
  let sf := scalarVec ((1 / 10 : ℝ) * Real.sin (vecFst x₁ 0)) -
    scalarVec ((1 / 10 : ℝ) * Real.sin (vecFst x₂ 0))
  let ss := scalarVec ((1 / 20 : ℝ) * Real.sin (vecFst x₁ 0)) -
    scalarVec ((1 / 20 : ℝ) * Real.sin (vecFst x₂ 0))
  have h1 : (scalarVec ((1 / 10 : ℝ) * Real.sin (vecFst x₁ 0)) + (1 / 20 : ℝ) • vecSnd x₁ + u₁) -
      (scalarVec ((1 / 10 : ℝ) * Real.sin (vecFst x₂ 0)) + (1 / 20 : ℝ) • vecSnd x₂ + u₂) =
      sf + (1 / 20 : ℝ) • vecSnd (x₁ - x₂) + (u₁ - u₂) := by
    dsimp only [sf]; rw [vecSnd_sub, smul_sub]; abel
  have h2 : ((1 / 10 : ℝ) • vecSnd x₁ + scalarVec ((1 / 20 : ℝ) * Real.sin (vecFst x₁ 0))) -
      ((1 / 10 : ℝ) • vecSnd x₂ + scalarVec ((1 / 20 : ℝ) * Real.sin (vecFst x₂ 0))) =
      (1 / 10 : ℝ) • vecSnd (x₁ - x₂) + ss := by
    dsimp only [ss]; rw [vecSnd_sub, smul_sub]; abel
  rw [h1, h2]
  have hsf : ‖sf‖ ≤ (1 / 10 : ℝ) * ‖x₁ - x₂‖ :=
    le_trans (norm_scalar_sin_diff_le (by norm_num) (vecFst x₁) (vecFst x₂))
      (mul_le_mul_of_nonneg_left (vecFst_sub x₁ x₂ ▸ norm_vecFst_le _) (by norm_num))
  have hss : ‖ss‖ ≤ (1 / 20 : ℝ) * ‖x₁ - x₂‖ :=
    le_trans (norm_scalar_sin_diff_le (by norm_num) (vecFst x₁) (vecFst x₂))
      (mul_le_mul_of_nonneg_left (vecFst_sub x₁ x₂ ▸ norm_vecFst_le _) (by norm_num))
  have hsnd1 : ‖(1 / 20 : ℝ) • vecSnd (x₁ - x₂)‖ ≤ (1 / 20 : ℝ) * ‖x₁ - x₂‖ :=
    le_trans (norm_smul_euc_le _ (by norm_num) _)
      (mul_le_mul_of_nonneg_left (norm_vecSnd_le _) (by norm_num))
  have hsnd2 : ‖(1 / 10 : ℝ) • vecSnd (x₁ - x₂)‖ ≤ (1 / 10 : ℝ) * ‖x₁ - x₂‖ :=
    le_trans (norm_smul_euc_le _ (by norm_num) _)
      (mul_le_mul_of_nonneg_left (norm_vecSnd_le _) (by norm_num))
  linarith [norm_vecPair_le_add (sf + (1 / 20 : ℝ) • vecSnd (x₁ - x₂) + (u₁ - u₂))
      ((1 / 10 : ℝ) • vecSnd (x₁ - x₂) + ss),
    norm_add_le (sf + (1 / 20 : ℝ) • vecSnd (x₁ - x₂)) (u₁ - u₂),
    norm_add_le sf ((1 / 20 : ℝ) • vecSnd (x₁ - x₂)),
    norm_add_le ((1 / 10 : ℝ) • vecSnd (x₁ - x₂)) ss]

private theorem witnessKb_fo_sub_le (xh₁ xh₂ : Euc (1 + 1)) (u₁ u₂ y₁ y₂ : Euc 1) :
    ‖witnessKb.f_o xh₁ u₁ y₁ - witnessKb.f_o xh₂ u₂ y₂‖ ≤
      (9 / 20 : ℝ) * ‖xh₁ - xh₂‖ + ‖u₁ - u₂‖ + (3 / 20 : ℝ) * ‖y₁ - y₂‖ := by
  dsimp only [witnessKb]
  let p₁ := vecPair ((1 / 10 : ℝ) • (y₁ - vecFst xh₁))
    (scalarVec ((1 / 20 : ℝ) * Real.sin ((y₁ - vecFst xh₁) 0)))
  let p₂ := vecPair ((1 / 10 : ℝ) • (y₂ - vecFst xh₂))
    (scalarVec ((1 / 20 : ℝ) * Real.sin ((y₂ - vecFst xh₂) 0)))
  change ‖(witnessPlant.f xh₁ u₁ + p₁) - (witnessPlant.f xh₂ u₂ + p₂)‖ ≤ _
  rw [show (witnessPlant.f xh₁ u₁ + p₁) - (witnessPlant.f xh₂ u₂ + p₂) =
      (witnessPlant.f xh₁ u₁ - witnessPlant.f xh₂ u₂) + (p₁ - p₂) from by abel]
  have hp : ‖p₁ - p₂‖ ≤ (3 / 20 : ℝ) * (‖y₁ - y₂‖ + ‖xh₁ - xh₂‖) := by
    dsimp only [p₁, p₂]; rw [← vecPair_sub, ← smul_sub]
    have hd : ‖(y₁ - vecFst xh₁) - (y₂ - vecFst xh₂)‖ ≤ ‖y₁ - y₂‖ + ‖xh₁ - xh₂‖ := by
      rw [show (y₁ - vecFst xh₁) - (y₂ - vecFst xh₂) = (y₁ - y₂) - vecFst (xh₁ - xh₂) from by
        rw [vecFst_sub]; abel]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_vecFst_le _))
    have h1 : ‖(1 / 10 : ℝ) • ((y₁ - vecFst xh₁) - (y₂ - vecFst xh₂))‖ ≤
        (1 / 10 : ℝ) * (‖y₁ - y₂‖ + ‖xh₁ - xh₂‖) :=
      le_trans (norm_smul_euc_le _ (by norm_num) _)
        (mul_le_mul_of_nonneg_left hd (by norm_num))
    have h2 : ‖scalarVec ((1 / 20 : ℝ) * Real.sin ((y₁ - vecFst xh₁) 0)) -
        scalarVec ((1 / 20 : ℝ) * Real.sin ((y₂ - vecFst xh₂) 0))‖ ≤
        (1 / 20 : ℝ) * (‖y₁ - y₂‖ + ‖xh₁ - xh₂‖) :=
      le_trans (norm_scalar_sin_diff_le (by norm_num) _ _)
        (mul_le_mul_of_nonneg_left hd (by norm_num))
    linarith [norm_vecPair_le_add ((1 / 10 : ℝ) • ((y₁ - vecFst xh₁) - (y₂ - vecFst xh₂)))
      (scalarVec ((1 / 20 : ℝ) * Real.sin ((y₁ - vecFst xh₁) 0)) -
        scalarVec ((1 / 20 : ℝ) * Real.sin ((y₂ - vecFst xh₂) 0)))]
  linarith [norm_add_le (witnessPlant.f xh₁ u₁ - witnessPlant.f xh₂ u₂) (p₁ - p₂),
    witnessPlant_f_sub_le xh₁ xh₂ u₁ u₂]

private theorem witnessKb_k_sub_le (xh₁ xh₂ : Euc (1 + 1)) :
    ‖witnessKb.k xh₁ - witnessKb.k xh₂‖ ≤ (1 / 20 : ℝ) * ‖xh₁ - xh₂‖ := by
  dsimp only [witnessKb]
  rw [← smul_sub, ← vecFst_sub, norm_smul, Real.norm_eq_abs,
    show |(-1 / 20 : ℝ)| = 1 / 20 by norm_num]
  exact mul_le_mul_of_nonneg_left (norm_vecFst_le _) (by norm_num)

/-- `witnessPlant` and `witnessKb` satisfy Assumption A2 (`f(x, ū) = f_o(x, ū, c(x))`). -/
theorem witness_A2 : AssumptionA2 witnessPlant witnessKb := by
  rw [assumptionA2_def]; intro x u_bar
  dsimp only [witnessKb, witnessPlant]
  rw [sub_self, smul_zero, PiLp.zero_apply, Real.sin_zero, mul_zero, scalarVec_zero, vecPair_zero,
    add_zero]

/-- `witnessPlant` and `witnessKb` satisfy `IsInnovationInjection`. -/
theorem witness_Inj : IsInnovationInjection witnessPlant witnessKb := by
  rw [isInnovationInjection_def]; intro x₁ x₂ u₁ u₂ y_tilde
  have ha2 := (assumptionA2_def _ _).mp witness_A2
  rw [← ha2 x₁ u₁, ← ha2 x₂ u₂]
  dsimp only [witnessKb]
  have h1 : witnessPlant.c x₁ + y_tilde - vecFst x₁ = y_tilde := by
    dsimp only [witnessPlant]; exact add_sub_cancel_left _ _
  have h2 : witnessPlant.c x₂ + y_tilde - vecFst x₂ = y_tilde := by
    dsimp only [witnessPlant]; exact add_sub_cancel_left _ _
  rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left]

/-- `witnessKb` satisfies Assumption A3 (contracting and Lipschitz observer). -/
theorem witness_A3 : AssumptionA3 witnessKb := by
  rw [assumptionA3_def]; constructor
  · refine isContracting_of_sq_step witnessKb.observerSystem (81 / 400) (by norm_num) (by norm_num)
      (fun x₁ x₂ uy => ?_)
    rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
    have h1 := witnessKb_fo_sub_le x₁ x₂ (vecFst uy) (vecFst uy) (vecSnd uy) (vecSnd uy)
    rw [sub_self, norm_zero, sub_self, norm_zero] at h1
    have hle : ‖witnessKb.f_o x₁ (vecFst uy) (vecSnd uy) -
        witnessKb.f_o x₂ (vecFst uy) (vecSnd uy)‖ ≤ (9 / 20 : ℝ) * ‖x₁ - x₂‖ := by linarith
    nlinarith [norm_sq_le_of_norm_le hle]
  · refine isLipschitzSystem_of_contractive_step witnessKb.observerSystem
      (ρ := 9 / 20) (L_f := 2) (L_h := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x₁ x₂ uy₁ uy₂ => ?_) (fun _ _ uy₁ uy₂ => by simp [norm_nonneg (uy₁ - uy₂)])
    rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
    linarith [witnessKb_fo_sub_le x₁ x₂ (vecFst uy₁) (vecFst uy₂) (vecSnd uy₁) (vecSnd uy₂),
      vecFst_sub uy₁ uy₂ ▸ norm_vecFst_le (uy₁ - uy₂),
      vecSnd_sub uy₁ uy₂ ▸ norm_vecSnd_le (uy₁ - uy₂), norm_nonneg (uy₁ - uy₂)]

/-- `witnessPlant` and `witnessKb` satisfy Assumption A4 (Lipschitz maps and `C¹` plant `f`). -/
theorem witness_A4 : AssumptionA4 witnessPlant witnessKb := by
  rw [assumptionA4_def]
  refine ⟨isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_),
    isLipschitzMap_mk 1 zero_lt_one (fun a b => ?_),
    isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_),
    isLipschitzMap_mk 1 zero_lt_one (fun a b => ?_),
    fun u_bar => ?_⟩
  · have h1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := le_max_left _ _
    have h2 : ‖a.2 - b.2‖ ≤ ‖a - b‖ := le_max_right _ _
    linarith [witnessPlant_f_sub_le a.1 b.1 a.2 b.2, norm_nonneg (a - b)]
  · dsimp only [witnessPlant]; rw [← vecFst_sub, one_mul]; exact norm_vecFst_le _
  · linarith [witnessKb_fo_sub_le a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2,
      (norm_triple_proj a b).1, (norm_triple_proj a b).2.1, (norm_triple_proj a b).2.2,
      norm_nonneg (a - b)]
  · linarith [witnessKb_k_sub_le a b, norm_nonneg (a - b)]
  · dsimp only [witnessPlant]
    have hsin1 : ContDiff ℝ 1 (fun x : Euc (1 + 1) =>
        scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst x) 0))) :=
      (contDiff_scalar_sin (1 / 10)).comp (contDiff_vecFst (a := 1) (b := 1))
    have hsin2 : ContDiff ℝ 1 (fun x : Euc (1 + 1) =>
        scalarVec ((1 / 20 : ℝ) * Real.sin ((vecFst x) 0))) :=
      (contDiff_scalar_sin (1 / 20)).comp (contDiff_vecFst (a := 1) (b := 1))
    have hsnd1 : ContDiff ℝ 1 (fun x : Euc (1 + 1) => (1 / 20 : ℝ) • vecSnd x) :=
      (contDiff_const (c := (1 / 20 : ℝ))).smul (contDiff_vecSnd (a := 1) (b := 1))
    have hsnd2 : ContDiff ℝ 1 (fun x : Euc (1 + 1) => (1 / 10 : ℝ) • vecSnd x) :=
      (contDiff_const (c := (1 / 10 : ℝ))).smul (contDiff_vecSnd (a := 1) (b := 1))
    have h1 : ContDiff ℝ 1 (fun x : Euc (1 + 1) =>
        scalarVec ((1 / 10 : ℝ) * Real.sin ((vecFst x) 0)) + (1 / 20 : ℝ) • vecSnd x + u_bar) :=
      (hsin1.add hsnd1).add contDiff_const
    have h2 : ContDiff ℝ 1 (fun x : Euc (1 + 1) =>
        (1 / 10 : ℝ) • vecSnd x + scalarVec ((1 / 20 : ℝ) * Real.sin ((vecFst x) 0))) :=
      hsnd2.add hsin2
    exact (contDiff_vecPair (a := 1) (b := 1)).comp (h1.prodMk h2)

/-- `witnessPlant` and `witnessKb` satisfy Assumption A5 (and hence also Assumption A1). -/
theorem witness_A5 : AssumptionA5 witnessPlant witnessKb := by
  rw [assumptionA5_def]
  have hstep_lip : ∀ (s₁ s₂ : Euc ((1 + 1) + (1 + 1))) (w₁ w₂ : Euc (1 + (1 + 1) + 1)),
      ‖(disturbedBaseClosedLoopSystem witnessPlant witnessKb).f s₁ w₁ -
        (disturbedBaseClosedLoopSystem witnessPlant witnessKb).f s₂ w₂‖ ≤
        (9 / 10 : ℝ) * ‖s₁ - s₂‖ + 4 * ‖w₁ - w₂‖ := by
    intro s₁ s₂ w₁ w₂
    rw [disturbedBaseClosedLoopSystem_f, disturbedBaseClosedLoopSystem_f, ← vecPair_sub]
    let u₁ := witnessKb.k (vecSnd s₁) + vecFst (vecFst w₁)
    let u₂ := witnessKb.k (vecSnd s₂) + vecFst (vecFst w₂)
    let y₁ := witnessPlant.c (vecFst s₁) + vecSnd w₁
    let y₂ := witnessPlant.c (vecFst s₂) + vecSnd w₂
    have hu : ‖u₁ - u₂‖ ≤ (1 / 20 : ℝ) * ‖vecSnd (s₁ - s₂)‖ + ‖w₁ - w₂‖ := by
      dsimp only [u₁, u₂]
      rw [show (witnessKb.k (vecSnd s₁) + vecFst (vecFst w₁)) -
          (witnessKb.k (vecSnd s₂) + vecFst (vecFst w₂)) =
          (witnessKb.k (vecSnd s₁) - witnessKb.k (vecSnd s₂)) +
            (vecFst (vecFst w₁) - vecFst (vecFst w₂)) from by abel]
      linarith [norm_add_le (witnessKb.k (vecSnd s₁) - witnessKb.k (vecSnd s₂))
          (vecFst (vecFst w₁) - vecFst (vecFst w₂)),
        vecSnd_sub s₁ s₂ ▸ witnessKb_k_sub_le (vecSnd s₁) (vecSnd s₂), norm_w_fst w₁ w₂]
    have hy : ‖y₁ - y₂‖ ≤ ‖vecFst (s₁ - s₂)‖ + ‖w₁ - w₂‖ := by
      dsimp only [y₁, y₂, witnessPlant]
      rw [show (vecFst (vecFst s₁) + vecSnd w₁) - (vecFst (vecFst s₂) + vecSnd w₂) =
          vecFst (vecFst (s₁ - s₂)) + (vecSnd w₁ - vecSnd w₂) from by
        rw [vecFst_sub, vecFst_sub]; abel]
      linarith [norm_add_le (vecFst (vecFst (s₁ - s₂))) (vecSnd w₁ - vecSnd w₂),
        norm_vecFst_le (vecFst (s₁ - s₂)), norm_w_snd w₁ w₂]
    have hf1 : ‖(witnessPlant.f (vecFst s₁) u₁ + vecSnd (vecFst w₁)) -
        (witnessPlant.f (vecFst s₂) u₂ + vecSnd (vecFst w₂))‖ ≤
        (3 / 10 : ℝ) * ‖vecFst (s₁ - s₂)‖ + (1 / 20 : ℝ) * ‖vecSnd (s₁ - s₂)‖ +
          2 * ‖w₁ - w₂‖ := by
      rw [show (witnessPlant.f (vecFst s₁) u₁ + vecSnd (vecFst w₁)) -
          (witnessPlant.f (vecFst s₂) u₂ + vecSnd (vecFst w₂)) =
          (witnessPlant.f (vecFst s₁) u₁ - witnessPlant.f (vecFst s₂) u₂) +
            (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)) from by abel]
      linarith [norm_add_le (witnessPlant.f (vecFst s₁) u₁ - witnessPlant.f (vecFst s₂) u₂)
          (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)),
        vecFst_sub s₁ s₂ ▸ witnessPlant_f_sub_le (vecFst s₁) (vecFst s₂) u₁ u₂,
        norm_w_mid w₁ w₂]
    have hf2 : ‖witnessKb.f_o (vecSnd s₁) u₁ y₁ - witnessKb.f_o (vecSnd s₂) u₂ y₂‖ ≤
        (3 / 20 : ℝ) * ‖vecFst (s₁ - s₂)‖ + (1 / 2 : ℝ) * ‖vecSnd (s₁ - s₂)‖ +
          (23 / 20 : ℝ) * ‖w₁ - w₂‖ := by
      linarith [vecSnd_sub s₁ s₂ ▸ witnessKb_fo_sub_le (vecSnd s₁) (vecSnd s₂) u₁ u₂ y₁ y₂]
    have hsum := euc_sum_le (s₁ - s₂)
    linarith [norm_vecPair_le_add
      ((witnessPlant.f (vecFst s₁) u₁ + vecSnd (vecFst w₁)) -
        (witnessPlant.f (vecFst s₂) u₂ + vecSnd (vecFst w₂)))
      (witnessKb.f_o (vecSnd s₁) u₁ y₁ - witnessKb.f_o (vecSnd s₂) u₂ y₂),
      norm_nonneg (vecFst (s₁ - s₂)), norm_nonneg (vecSnd (s₁ - s₂)), norm_nonneg (w₁ - w₂)]
  refine ⟨isContracting_of_sq_step _ (81 / 100) (by norm_num) (by norm_num) (fun s₁ s₂ w => ?_),
    isLipschitzSystem_of_contractive_step _ (ρ := 9 / 10) (L_f := 4) (L_h := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstep_lip (fun s₁ s₂ w₁ w₂ => ?_)⟩
  · have h0 := hstep_lip s₁ s₂ w w
    rw [sub_self, norm_zero, mul_zero, add_zero] at h0
    nlinarith [norm_sq_le_of_norm_le h0]
  · rw [disturbedBaseClosedLoopSystem_h, disturbedBaseClosedLoopSystem_h, ← vecPair_sub]
    linarith [norm_vecPair_le_add (vecFst s₁ - vecFst s₂)
        (witnessKb.k (vecSnd s₁) - witnessKb.k (vecSnd s₂)),
      vecFst_sub s₁ s₂ ▸ norm_vecFst_le (s₁ - s₂),
      vecSnd_sub s₁ s₂ ▸ witnessKb_k_sub_le (vecSnd s₁) (vecSnd s₂),
      norm_vecSnd_le (s₁ - s₂), norm_nonneg (s₁ - s₂), norm_nonneg (w₁ - w₂)]

/-- `witnessPlant` and `witnessKb` satisfy Assumption A1. -/
theorem witness_A1 : AssumptionA1 witnessPlant witnessKb :=
  assumptionA5_implies_assumptionA1 witnessPlant witnessKb witness_A5

/-- `witnessQ` is contracting, Lipschitz, and has globally Lipschitz maps `f_q, h_q`. -/
theorem witness_Q_valid :
    IsContracting witnessQ.toSystem ∧
    IsLipschitzSystem witnessQ.toSystem ∧
    witnessQ.IsLipschitzMaps := by
  have hfq : ∀ (q₁ q₂ : Euc 1) (ry₁ ry₂ : Euc (1 + 1)),
      ‖witnessQ.toSystem.f q₁ ry₁ - witnessQ.toSystem.f q₂ ry₂‖ ≤
        (1 / 4 : ℝ) * ‖q₁ - q₂‖ + (1 / 2 : ℝ) * ‖ry₁ - ry₂‖ := by
    intro q₁ q₂ ry₁ ry₂
    rw [YoulaParameter.toSystem_f, YoulaParameter.toSystem_f]; dsimp only [witnessQ]
    let sq := scalarVec ((1 / 4 : ℝ) * Real.sin (q₁ 0)) - scalarVec ((1 / 4 : ℝ) * Real.sin (q₂ 0))
    rw [show (scalarVec ((1 / 4 : ℝ) * Real.sin (q₁ 0)) + (1 / 4 : ℝ) • vecFst ry₁ +
          (1 / 4 : ℝ) • vecSnd ry₁) -
        (scalarVec ((1 / 4 : ℝ) * Real.sin (q₂ 0)) + (1 / 4 : ℝ) • vecFst ry₂ +
          (1 / 4 : ℝ) • vecSnd ry₂) =
        sq + (1 / 4 : ℝ) • vecFst (ry₁ - ry₂) + (1 / 4 : ℝ) • vecSnd (ry₁ - ry₂) from by
      dsimp only [sq]; rw [vecFst_sub, vecSnd_sub, smul_sub, smul_sub]; abel]
    have h1 : ‖(1 / 4 : ℝ) • vecFst (ry₁ - ry₂)‖ ≤ (1 / 4 : ℝ) * ‖ry₁ - ry₂‖ :=
      le_trans (norm_smul_euc_le _ (by norm_num) _)
        (mul_le_mul_of_nonneg_left (norm_vecFst_le _) (by norm_num))
    have h2 : ‖(1 / 4 : ℝ) • vecSnd (ry₁ - ry₂)‖ ≤ (1 / 4 : ℝ) * ‖ry₁ - ry₂‖ :=
      le_trans (norm_smul_euc_le _ (by norm_num) _)
        (mul_le_mul_of_nonneg_left (norm_vecSnd_le _) (by norm_num))
    linarith [norm_add_le (sq + (1 / 4 : ℝ) • vecFst (ry₁ - ry₂))
        ((1 / 4 : ℝ) • vecSnd (ry₁ - ry₂)),
      norm_add_le sq ((1 / 4 : ℝ) • vecFst (ry₁ - ry₂)),
      norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) q₁ q₂]
  have hhq : ∀ (q₁ q₂ : Euc 1) (ry₁ ry₂ : Euc (1 + 1)),
      ‖witnessQ.toSystem.h q₁ ry₁ - witnessQ.toSystem.h q₂ ry₂‖ ≤
        (1 / 4 : ℝ) * (‖q₁ - q₂‖ + ‖ry₁ - ry₂‖) := by
    intro q₁ q₂ ry₁ ry₂
    rw [YoulaParameter.toSystem_h, YoulaParameter.toSystem_h]; dsimp only [witnessQ]
    let sy := scalarVec ((1 / 4 : ℝ) * Real.sin (vecSnd ry₁ 0)) -
      scalarVec ((1 / 4 : ℝ) * Real.sin (vecSnd ry₂ 0))
    rw [show ((1 / 4 : ℝ) • q₁ + scalarVec ((1 / 4 : ℝ) * Real.sin (vecSnd ry₁ 0))) -
        ((1 / 4 : ℝ) • q₂ + scalarVec ((1 / 4 : ℝ) * Real.sin (vecSnd ry₂ 0))) =
        (1 / 4 : ℝ) • (q₁ - q₂) + sy from by dsimp only [sy]; rw [smul_sub]; abel]
    have h1 : ‖(1 / 4 : ℝ) • (q₁ - q₂)‖ ≤ (1 / 4 : ℝ) * ‖q₁ - q₂‖ :=
      norm_smul_euc_le _ (by norm_num) _
    have h2 : ‖sy‖ ≤ (1 / 4 : ℝ) * ‖ry₁ - ry₂‖ :=
      le_trans (norm_scalar_sin_diff_le (by norm_num) (vecSnd ry₁) (vecSnd ry₂))
        (mul_le_mul_of_nonneg_left (vecSnd_sub ry₁ ry₂ ▸ norm_vecSnd_le _) (by norm_num))
    linarith [norm_add_le ((1 / 4 : ℝ) • (q₁ - q₂)) sy]
  refine ⟨isContracting_of_sq_step _ (1 / 16) (by norm_num) (by norm_num) (fun q₁ q₂ ry => ?_),
    isLipschitzSystem_of_contractive_step _ (ρ := 1 / 4) (L_f := 1 / 2) (L_h := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfq hhq,
    (YoulaParameter.isLipschitzMaps_def _).mpr ⟨isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_),
      isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_)⟩⟩
  · have h0 := hfq q₁ q₂ ry ry; rw [sub_self, norm_zero, mul_zero, add_zero] at h0
    nlinarith [norm_sq_le_of_norm_le h0]
  · have h0 := hfq a.1 b.1 (vecPair a.2.1 a.2.2) (vecPair b.2.1 b.2.2)
    rw [YoulaParameter.toSystem_f, YoulaParameter.toSystem_f, vecFst_vecPair, vecSnd_vecPair,
      vecFst_vecPair, vecSnd_vecPair, ← vecPair_sub] at h0
    linarith [norm_vecPair_le_add (a.2.1 - b.2.1) (a.2.2 - b.2.2),
      (norm_triple_proj a b).1, (norm_triple_proj a b).2.1, (norm_triple_proj a b).2.2,
      norm_nonneg (a - b)]
  · have h0 := hhq a.1 b.1 (vecPair a.2.1 a.2.2) (vecPair b.2.1 b.2.2)
    rw [YoulaParameter.toSystem_h, YoulaParameter.toSystem_h, vecFst_vecPair, vecSnd_vecPair,
      vecFst_vecPair, vecSnd_vecPair, ← vecPair_sub] at h0
    linarith [norm_vecPair_le_add (a.2.1 - b.2.1) (a.2.2 - b.2.2),
      (norm_triple_proj a b).1, (norm_triple_proj a b).2.1, (norm_triple_proj a b).2.2,
      norm_nonneg (a - b)]

/-- `witnessController` forms a contracting and Lipschitz disturbed closed-loop with
`witnessPlant`. -/
theorem witness_K_contr_lip :
    IsContracting (controllerDisturbedClosedLoopSystem witnessPlant witnessController) ∧
    IsLipschitzSystem (controllerDisturbedClosedLoopSystem witnessPlant witnessController) := by
  have hstep : ∀ (s₁ s₂ : Euc ((1 + 1) + 1)) (w₁ w₂ : Euc (1 + (1 + 1) + 1)),
      ‖(controllerDisturbedClosedLoopSystem witnessPlant witnessController).f s₁ w₁ -
        (controllerDisturbedClosedLoopSystem witnessPlant witnessController).f s₂ w₂‖ ≤
        (9 / 10 : ℝ) * ‖s₁ - s₂‖ + 3 * ‖w₁ - w₂‖ := by
    intro s₁ s₂ w₁ w₂
    rw [controllerDisturbedClosedLoopSystem_f, controllerDisturbedClosedLoopSystem_f,
      ← vecPair_sub]
    let y₁ := witnessPlant.c (vecFst s₁) + vecSnd w₁
    let y₂ := witnessPlant.c (vecFst s₂) + vecSnd w₂
    have hy : ‖y₁ - y₂‖ ≤ ‖vecFst (s₁ - s₂)‖ + ‖w₁ - w₂‖ := by
      dsimp only [y₁, y₂, witnessPlant]
      rw [show (vecFst (vecFst s₁) + vecSnd w₁) - (vecFst (vecFst s₂) + vecSnd w₂) =
          vecFst (vecFst (s₁ - s₂)) + (vecSnd w₁ - vecSnd w₂) from by
        rw [vecFst_sub, vecFst_sub]; abel]
      linarith [norm_add_le (vecFst (vecFst (s₁ - s₂))) (vecSnd w₁ - vecSnd w₂),
        norm_vecFst_le (vecFst (s₁ - s₂)), norm_w_snd w₁ w₂]
    have hg : ‖witnessController.g (vecSnd s₁) y₁ - witnessController.g (vecSnd s₂) y₂‖ ≤
        (1 / 10 : ℝ) * ‖vecSnd (s₁ - s₂)‖ + (1 / 10 : ℝ) * ‖vecFst (s₁ - s₂)‖ +
          (1 / 10 : ℝ) * ‖w₁ - w₂‖ := by
      dsimp only [witnessController]
      let sy := scalarVec ((1 / 10 : ℝ) * Real.sin (y₁ 0)) -
        scalarVec ((1 / 10 : ℝ) * Real.sin (y₂ 0))
      rw [show ((1 / 10 : ℝ) • vecSnd s₁ + scalarVec ((1 / 10 : ℝ) * Real.sin (y₁ 0))) -
          ((1 / 10 : ℝ) • vecSnd s₂ + scalarVec ((1 / 10 : ℝ) * Real.sin (y₂ 0))) =
          (1 / 10 : ℝ) • vecSnd (s₁ - s₂) + sy from by
        dsimp only [sy]; rw [vecSnd_sub, smul_sub]; abel]
      have h1 := norm_smul_euc_le (1 / 10 : ℝ) (by norm_num) (vecSnd (s₁ - s₂))
      linarith [norm_add_le ((1 / 10 : ℝ) • vecSnd (s₁ - s₂)) sy,
        norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 10) y₁ y₂]
    have hh : ‖witnessController.h (vecSnd s₁) y₁ - witnessController.h (vecSnd s₂) y₂‖ ≤
        (1 / 5 : ℝ) * ‖vecSnd (s₁ - s₂)‖ + (1 / 5 : ℝ) * ‖vecFst (s₁ - s₂)‖ +
          (1 / 5 : ℝ) * ‖w₁ - w₂‖ := by
      dsimp only [witnessController]
      let sy := scalarVec ((1 / 5 : ℝ) * Real.sin (y₁ 0)) -
        scalarVec ((1 / 5 : ℝ) * Real.sin (y₂ 0))
      rw [show ((1 / 5 : ℝ) • vecSnd s₁ + scalarVec ((1 / 5 : ℝ) * Real.sin (y₁ 0))) -
          ((1 / 5 : ℝ) • vecSnd s₂ + scalarVec ((1 / 5 : ℝ) * Real.sin (y₂ 0))) =
          (1 / 5 : ℝ) • vecSnd (s₁ - s₂) + sy from by
        dsimp only [sy]; rw [vecSnd_sub, smul_sub]; abel]
      have h1 := norm_smul_euc_le (1 / 5 : ℝ) (by norm_num) (vecSnd (s₁ - s₂))
      linarith [norm_add_le ((1 / 5 : ℝ) • vecSnd (s₁ - s₂)) sy,
        norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 5) y₁ y₂]
    have hf : ‖(witnessPlant.f (vecFst s₁) (witnessController.g (vecSnd s₁) y₁ +
            vecFst (vecFst w₁)) + vecSnd (vecFst w₁)) -
        (witnessPlant.f (vecFst s₂) (witnessController.g (vecSnd s₂) y₂ +
            vecFst (vecFst w₂)) + vecSnd (vecFst w₂))‖ ≤
        (2 / 5 : ℝ) * ‖vecFst (s₁ - s₂)‖ + (1 / 10 : ℝ) * ‖vecSnd (s₁ - s₂)‖ +
          (21 / 10 : ℝ) * ‖w₁ - w₂‖ := by
      let g₁ := witnessController.g (vecSnd s₁) y₁
      let g₂ := witnessController.g (vecSnd s₂) y₂
      rw [show (witnessPlant.f (vecFst s₁) (g₁ + vecFst (vecFst w₁)) + vecSnd (vecFst w₁)) -
          (witnessPlant.f (vecFst s₂) (g₂ + vecFst (vecFst w₂)) + vecSnd (vecFst w₂)) =
          (witnessPlant.f (vecFst s₁) (g₁ + vecFst (vecFst w₁)) -
            witnessPlant.f (vecFst s₂) (g₂ + vecFst (vecFst w₂))) +
          (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)) from by abel]
      have hu : ‖(g₁ + vecFst (vecFst w₁)) - (g₂ + vecFst (vecFst w₂))‖ ≤
          ‖g₁ - g₂‖ + ‖w₁ - w₂‖ := by
        rw [show (g₁ + vecFst (vecFst w₁)) - (g₂ + vecFst (vecFst w₂)) =
            (g₁ - g₂) + (vecFst (vecFst w₁) - vecFst (vecFst w₂)) from by abel]
        linarith [norm_add_le (g₁ - g₂) (vecFst (vecFst w₁) - vecFst (vecFst w₂)),
          norm_w_fst w₁ w₂]
      linarith [norm_add_le (witnessPlant.f (vecFst s₁) (g₁ + vecFst (vecFst w₁)) -
          witnessPlant.f (vecFst s₂) (g₂ + vecFst (vecFst w₂)))
          (vecSnd (vecFst w₁) - vecSnd (vecFst w₂)),
        vecFst_sub s₁ s₂ ▸ witnessPlant_f_sub_le (vecFst s₁) (vecFst s₂)
          (g₁ + vecFst (vecFst w₁)) (g₂ + vecFst (vecFst w₂)), norm_w_mid w₁ w₂]
    linarith [norm_vecPair_le_add
        ((witnessPlant.f (vecFst s₁) (witnessController.g (vecSnd s₁) y₁ + vecFst (vecFst w₁)) +
          vecSnd (vecFst w₁)) -
         (witnessPlant.f (vecFst s₂) (witnessController.g (vecSnd s₂) y₂ + vecFst (vecFst w₂)) +
          vecSnd (vecFst w₂)))
        (witnessController.h (vecSnd s₁) y₁ - witnessController.h (vecSnd s₂) y₂),
      euc_sum_le (s₁ - s₂), norm_nonneg (vecFst (s₁ - s₂)), norm_nonneg (vecSnd (s₁ - s₂)),
      norm_nonneg (w₁ - w₂)]
  refine ⟨isContracting_of_sq_step _ (81 / 100) (by norm_num) (by norm_num) (fun s₁ s₂ w => ?_),
    isLipschitzSystem_of_contractive_step _ (ρ := 9 / 10) (L_f := 3) (L_h := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstep (fun s₁ s₂ w₁ w₂ => ?_)⟩
  · have h0 := hstep s₁ s₂ w w; rw [sub_self, norm_zero, mul_zero, add_zero] at h0
    nlinarith [norm_sq_le_of_norm_le h0]
  · rw [controllerDisturbedClosedLoopSystem_h, controllerDisturbedClosedLoopSystem_h,
      ← vecPair_sub]
    let y₁ := witnessPlant.c (vecFst s₁) + vecSnd w₁
    let y₂ := witnessPlant.c (vecFst s₂) + vecSnd w₂
    have hy : ‖y₁ - y₂‖ ≤ ‖s₁ - s₂‖ + ‖w₁ - w₂‖ := by
      dsimp only [y₁, y₂, witnessPlant]
      rw [show (vecFst (vecFst s₁) + vecSnd w₁) - (vecFst (vecFst s₂) + vecSnd w₂) =
          vecFst (vecFst (s₁ - s₂)) + (vecSnd w₁ - vecSnd w₂) from by
        rw [vecFst_sub, vecFst_sub]; abel]
      linarith [norm_add_le (vecFst (vecFst (s₁ - s₂))) (vecSnd w₁ - vecSnd w₂),
        norm_vecFst_le (vecFst (s₁ - s₂)), norm_vecFst_le (s₁ - s₂), norm_w_snd w₁ w₂]
    have hg : ‖witnessController.g (vecSnd s₁) y₁ - witnessController.g (vecSnd s₂) y₂‖ ≤
        (1 / 5 : ℝ) * ‖s₁ - s₂‖ + (1 / 10 : ℝ) * ‖w₁ - w₂‖ := by
      dsimp only [witnessController]
      let sy := scalarVec ((1 / 10 : ℝ) * Real.sin (y₁ 0)) -
        scalarVec ((1 / 10 : ℝ) * Real.sin (y₂ 0))
      rw [show ((1 / 10 : ℝ) • vecSnd s₁ + scalarVec ((1 / 10 : ℝ) * Real.sin (y₁ 0))) -
          ((1 / 10 : ℝ) • vecSnd s₂ + scalarVec ((1 / 10 : ℝ) * Real.sin (y₂ 0))) =
          (1 / 10 : ℝ) • vecSnd (s₁ - s₂) + sy from by
        dsimp only [sy]; rw [vecSnd_sub, smul_sub]; abel]
      have h1 : ‖(1 / 10 : ℝ) • vecSnd (s₁ - s₂)‖ ≤ (1 / 10 : ℝ) * ‖s₁ - s₂‖ :=
        le_trans (norm_smul_euc_le _ (by norm_num) _)
          (mul_le_mul_of_nonneg_left (norm_vecSnd_le _) (by norm_num))
      linarith [norm_add_le ((1 / 10 : ℝ) • vecSnd (s₁ - s₂)) sy,
        norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 10) y₁ y₂]
    linarith [norm_vecPair_le_add (vecFst s₁ - vecFst s₂)
        (witnessController.g (vecSnd s₁) y₁ - witnessController.g (vecSnd s₂) y₂),
      vecFst_sub s₁ s₂ ▸ norm_vecFst_le (s₁ - s₂), norm_nonneg (s₁ - s₂), norm_nonneg (w₁ - w₂)]

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 1 (`thm_forward`)**:
On the 2-state partially-observed nonlinear plant `witnessPlant` (`n = 2, m = p = q = 1`),
all hypotheses of `thm_forward` hold simultaneously and yield a contracting-with-transients and
Lipschitz closed-loop system. -/
theorem witness_thm_forward_inhabited :
    AssumptionA1 witnessPlant witnessKb ∧
    AssumptionA2 witnessPlant witnessKb ∧
    AssumptionA3 witnessKb ∧
    AssumptionA4 witnessPlant witnessKb ∧
    IsContracting witnessQ.toSystem ∧
    IsLipschitzSystem witnessQ.toSystem ∧
    witnessQ.IsLipschitzMaps ∧
    IsContractingWithTransients (youlaClosedLoopSystem witnessPlant witnessKb witnessQ) ∧
    IsLipschitzSystem (youlaClosedLoopSystem witnessPlant witnessKb witnessQ) := by
  have hcl := thm_forward witnessPlant witnessKb witnessQ
    witness_A1 witness_A2 witness_A3 witness_A4
    witness_Q_valid.1 witness_Q_valid.2.1 witness_Q_valid.2.2
  exact ⟨witness_A1, witness_A2, witness_A3, witness_A4,
    witness_Q_valid.1, witness_Q_valid.2.1, witness_Q_valid.2.2, hcl.1, hcl.2⟩

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 2 (`thm_reverse`)**:
On the 2-state partially-observed nonlinear plant `witnessPlant` (`n = 2, m = p = k = 1`),
all hypotheses of `thm_reverse` (including `IsInnovationInjection`) hold simultaneously and yield
a contracting and Lipschitz Youla parameter representing `witnessController`. -/
theorem witness_thm_reverse_inhabited :
    AssumptionA2 witnessPlant witnessKb ∧
    AssumptionA3 witnessKb ∧
    AssumptionA4 witnessPlant witnessKb ∧
    AssumptionA5 witnessPlant witnessKb ∧
    IsInnovationInjection witnessPlant witnessKb ∧
    IsContracting (controllerDisturbedClosedLoopSystem witnessPlant witnessController) ∧
    IsLipschitzSystem (controllerDisturbedClosedLoopSystem witnessPlant witnessController) ∧
    ∃ (q : ℕ) (Q : YoulaParameter 1 1 q),
      IsContracting Q.toSystem ∧
      IsLipschitzSystem Q.toSystem ∧
      ControllerRepresents witnessPlant witnessKb witnessController Q :=
  ⟨witness_A2, witness_A3, witness_A4, witness_A5, witness_Inj,
    witness_K_contr_lip.1, witness_K_contr_lip.2,
    thm_reverse witnessPlant witnessKb witnessController
      witness_A2 witness_A4 witness_Inj
      witness_K_contr_lip.1 witness_K_contr_lip.2⟩

/-- **Non-Vacuity Witness for Remark 1 (`youlaDisturbedClosedLoop_states_bounded`)**:
On the 2-state partially-observed nonlinear system `(witnessPlant, witnessKb, witnessQ)`, every
bounded reference and bounded process/measurement disturbance yields a uniformly bounded disturbed
closed-loop state trajectory. -/
theorem witness_remark1_bounded (s₀ : Euc ((1 + 1) + (1 + 1) + 1))
    {r : Signal 1} {d_x : Signal (1 + 1)} {d_y : Signal 1}
    (hr : IsBoundedSignal r) (hdx : IsBoundedSignal d_x) (hdy : IsBoundedSignal d_y) :
    IsBoundedSignal
      ((youlaDisturbedClosedLoopSystem witnessPlant witnessKb witnessQ).stateTraj s₀
        (vecTripleSignal r d_x d_y)) :=
  youlaDisturbedClosedLoop_states_bounded witnessPlant witnessKb witnessQ
    witness_A1 witness_A2 witness_A3 witness_A4
    witness_Q_valid.1 witness_Q_valid.2.2 s₀ hr hdx hdy

end Papers.arxiv_2304_06193
