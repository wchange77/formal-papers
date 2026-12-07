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

public import Papers.arxiv_2304_06193.ForwardYoula
public import Papers.arxiv_2304_06193.ReverseYoula
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Example 1 (`eg:counterexample`): Disturbance Counterexample (`arXiv:2304.06193v1`)

This module formalizes **Example 1 (`eg:counterexample`, `main.tex` lines 289–302)** under
standard Lean axioms:
* `ex1Plant`, `ex1Kb`, `ex1Q` modeling the scalar nonlinear system
  `x_{t+1} = 0.5 sin(x_t) + ũ_t + d_t`, `x̂_{t+1} = 0.5 sin(x̂_t) + ũ_t`, `ũ_t = 10(x_t - x̂_t)`.
* **Zero-disturbance case (`d_t ≡ 0`)**: `ex1_A1`–`ex1_A4`, `ex1_Q_contr_lip_maps`, and
  `ex1_zero_disturbance_valid`, establishing via **Theorem 1 (`thm_forward`)** that
  `youlaClosedLoopSystem ex1Plant ex1Kb ex1Q` is contracting with transients and Lipschitz.
* **Constant-disturbance case (`d_t ≡ 1`)**: `ex1DisturbedSystem`
  (`x_{t+1} = 0.5 sin(x_t) + 10(x_t - x̂_t) + 1`, `x̂_{t+1} = 0.5 sin(x̂_t) + 10(x_t - x̂_t)`)
  admits **three distinct equilibria** `s₁, s₂, s₃ ∈ ℝ^{1+1}` with `x̂₁ ∈ (0, 3π)`,
  `x̂₂ ∈ (3π, 4π)`, `x̂₃ ∈ (4π, 5π)` via Banach's contraction mapping theorem and the Intermediate
  Value Theorem (`ex1_disturbed_three_equilibria`), and is therefore neither contracting nor
  contracting with transients (`ex1_disturbed_not_contracting`).
-/

public section

namespace Papers.arxiv_2304_06193

open scoped NNReal

/-! ## Smoothness, Contraction & Lipschitz Utilities -/

private theorem norm_sq_le_of_norm_le {E : Type*} [SeminormedAddGroup E] {u : E} {r : ℝ}
    (h : ‖u‖ ≤ r) : ‖u‖ ^ 2 ≤ r ^ 2 :=
  sq_le_sq' (by linarith [norm_nonneg u]) h

/-- Criterion for `IsContracting` via a `C¹` quadratic-bounded Lyapunov function `V` on `Euc n`. -/
theorem isContracting_of_weighted_sq {n m p : ℕ} (T : System n m p)
    (V : Euc n × Euc n → ℝ) (c₁ c₂ α : ℝ) (hV : ContDiff ℝ 1 V)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hbounds : ∀ x₁ x₂ : Euc n, c₁ * ‖x₁ - x₂‖ ^ 2 ≤ V (x₁, x₂) ∧ V (x₁, x₂) ≤ c₂ * ‖x₁ - x₂‖ ^ 2)
    (hstep : ∀ x₁ x₂ u, V (T.f x₁ u, T.f x₂ u) ≤ α * V (x₁, x₂)) :
    IsContracting T :=
  (isContracting_iff_step T).mpr ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, hstep⟩

/-- Criterion for `IsContracting` when the squared Euclidean norm contracts at rate `α < 1`. -/
theorem isContracting_of_sq_step {n m p : ℕ} (T : System n m p) (α : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (h : ∀ x₁ x₂ u, ‖T.f x₁ u - T.f x₂ u‖ ^ 2 ≤ α * ‖x₁ - x₂‖ ^ 2) :
    IsContracting T :=
  isContracting_of_weighted_sq T (fun p => ‖p.1 - p.2‖ ^ 2) 1 1 α
    ((contDiff_fst.sub contDiff_snd).norm_sq ℝ) zero_lt_one le_rfl hα₀ hα₁
    (fun _ _ => by simp) h

/-- Constructor for `IsLipschitzMap` from a positive Lipschitz constant `L > 0`. -/
theorem isLipschitzMap_mk {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {f : α → β} (L : ℝ) (hL : 0 < L)
    (hf : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖) : IsLipschitzMap f :=
  (isLipschitzMap_def _).mpr ⟨L, (isLipschitzMapWith_def _ _).mpr ⟨hL, hf⟩⟩

/-- Lipschitz bound `‖c sin(u_0) - c sin(v_0)‖ ≤ c ‖u - v‖` on `Euc 1` for `0 ≤ c`. -/
theorem norm_scalar_sin_diff_le {c : ℝ} (hc : 0 ≤ c) (u v : Euc 1) :
    ‖scalarVec (c * Real.sin (u 0)) - scalarVec (c * Real.sin (v 0))‖ ≤ c * ‖u - v‖ := by
  rw [← scalarVec_sub, ← mul_sub, norm_scalarVec, abs_mul, abs_of_nonneg hc,
    ← show |u 0 - v 0| = ‖u - v‖ by conv_rhs => rw [eq_scalarVec (u - v)]; simp]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (u 0) (v 0)) hc

private theorem inner_vecPair_eq {a b : ℕ} (u x : Euc a) (v y : Euc b) :
    @inner ℝ (Euc (a + b)) _ (vecPair u v) (vecPair x y) =
      @inner ℝ (Euc a) _ u x + @inner ℝ (Euc b) _ v y := by
  have h1 : 4 * @inner ℝ (Euc (a + b)) _ (vecPair u v) (vecPair x y) =
      ‖vecPair u v + vecPair x y‖ ^ 2 - ‖vecPair u v - vecPair x y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h2 : 4 * @inner ℝ (Euc a) _ u x = ‖u + x‖ ^ 2 - ‖u - x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h3 : 4 * @inner ℝ (Euc b) _ v y = ‖v + y‖ ^ 2 - ‖v - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  rw [← vecPair_add, ← vecPair_sub, norm_vecPair_sq, norm_vecPair_sq] at h1
  linarith

private theorem vecPair_smul_eq {a b : ℕ} (c : ℝ) (x : Euc a) (y : Euc b) :
    vecPair (c • x) (c • y) = c • vecPair x y := by
  have hsq : ‖vecPair (c • x) (c • y) - c • vecPair x y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_vecPair_eq, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_vecPair_sq, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, norm_vecPair_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private theorem vecFst_smul_eq {a b : ℕ} (c : ℝ) (z : Euc (a + b)) :
    vecFst (c • z) = c • vecFst z := by
  have h : c • z = vecPair (c • vecFst z) (c • vecSnd z) := by
    rw [vecPair_smul_eq, vecPair_vecFst_vecSnd]
  rw [h, vecFst_vecPair]

private theorem vecSnd_smul_eq {a b : ℕ} (c : ℝ) (z : Euc (a + b)) :
    vecSnd (c • z) = c • vecSnd z := by
  have h : c • z = vecPair (c • vecFst z) (c • vecSnd z) := by
    rw [vecPair_smul_eq, vecPair_vecFst_vecSnd]
  rw [h, vecSnd_vecPair]

private noncomputable def vecFstCLM (a b : ℕ) : Euc (a + b) →L[ℝ] Euc a :=
  LinearMap.mkContinuous
    { toFun := vecFst
      map_add' := vecFst_add
      map_smul' := fun c z => by simp [vecFst_smul_eq] }
    1 (fun z => by simpa using norm_vecFst_le z)

private noncomputable def vecSndCLM (a b : ℕ) : Euc (a + b) →L[ℝ] Euc b :=
  LinearMap.mkContinuous
    { toFun := vecSnd
      map_add' := vecSnd_add
      map_smul' := fun c z => by simp [vecSnd_smul_eq] }
    1 (fun z => by simpa using norm_vecSnd_le z)

private noncomputable def vecPairCLM (a b : ℕ) : (Euc a × Euc b) →L[ℝ] Euc (a + b) :=
  LinearMap.mkContinuous
    { toFun := fun p => vecPair p.1 p.2
      map_add' := fun p q => by change vecPair (p.1 + q.1) (p.2 + q.2) = _; rw [vecPair_add]
      map_smul' := fun c p => by
        change vecPair (c • p.1) (c • p.2) = c • vecPair p.1 p.2
        exact vecPair_smul_eq c p.1 p.2 }
    2 (fun p => by
      change ‖vecPair p.1 p.2‖ ≤ 2 * ‖p‖
      calc ‖vecPair p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_vecPair_le_add p.1 p.2
        _ ≤ ‖p‖ + ‖p‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * ‖p‖ := by ring)

private noncomputable def euc1CoordCLM : Euc 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x 0‖ ≤ 1 * ‖x‖
      conv_rhs => rw [eq_scalarVec x]
      rw [norm_scalarVec, one_mul, Real.norm_eq_abs])

private noncomputable def scalarVecCLM : ℝ →L[ℝ] Euc 1 :=
  LinearMap.mkContinuous
    { toFun := scalarVec
      map_add' := scalarVec_add
      map_smul' := fun c x => by simp [scalarVec_smul] }
    1 (fun x => by
      change ‖scalarVec x‖ ≤ 1 * ‖x‖
      rw [norm_scalarVec, Real.norm_eq_abs, one_mul])

/-- Smoothness (`C¹`) of `vecFst : ℝ^{a+b} → ℝ^a`. -/
theorem contDiff_vecFst {a b : ℕ} : ContDiff ℝ 1 (vecFst : Euc (a + b) → Euc a) :=
  (vecFstCLM a b).contDiff

/-- Smoothness (`C¹`) of `vecSnd : ℝ^{a+b} → ℝ^b`. -/
theorem contDiff_vecSnd {a b : ℕ} : ContDiff ℝ 1 (vecSnd : Euc (a + b) → Euc b) :=
  (vecSndCLM a b).contDiff

/-- Smoothness (`C¹`) of `(x, y) ↦ vecPair x y`. -/
theorem contDiff_vecPair {a b : ℕ} :
    ContDiff ℝ 1 (fun p : Euc a × Euc b => vecPair p.1 p.2) :=
  (vecPairCLM a b).contDiff

/-- Smoothness (`C¹`) of `x ↦ scalarVec (c * sin(x_0))` on `ℝ^1`. -/
theorem contDiff_scalar_sin (c : ℝ) :
    ContDiff ℝ 1 (fun x : Euc 1 => scalarVec (c * Real.sin (x 0))) :=
  scalarVecCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp euc1CoordCLM.contDiff))

private theorem norm_triple_proj {α β γ : Type*} [SeminormedAddGroup α] [SeminormedAddGroup β]
    [SeminormedAddGroup γ] (a b : α × β × γ) :
    ‖a.1 - b.1‖ ≤ ‖a - b‖ ∧ ‖a.2.1 - b.2.1‖ ≤ ‖a - b‖ ∧ ‖a.2.2 - b.2.2‖ ≤ ‖a - b‖ :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-! ## Example 1 (`eg:counterexample`, `main.tex` lines 289–302) -/

/-- Plant `𝒢` of Example 1 (`main.tex` line 293): `x_{t+1} = 0.5 sin(x_t) + ū_t`, `y_t = x_t`. -/
noncomputable def ex1Plant : Plant 1 1 1 where
  f x u_bar := scalarVec ((1 / 2 : ℝ) * Real.sin (x 0)) + u_bar
  c x := x

/-- Base controller `𝒦_b` of Example 1 (`main.tex` line 296):
`x̂_{t+1} = 0.5 sin(x̂_t) + ū_t`, `k(x̂_t) = 0`. -/
noncomputable def ex1Kb : BaseController 1 1 1 where
  f_o x_hat u_bar _ := scalarVec ((1 / 2 : ℝ) * Real.sin (x_hat 0)) + u_bar
  k _ := 0

/-- Static Youla gain `𝒬` of Example 1 (`main.tex` line 297): `ũ_t = 10 ỹ_t = 10(x_t - x̂_t)`
realized with state dimension `q = 0`. -/
noncomputable def ex1Q : YoulaParameter 1 1 0 where
  f_q _ _ _ := 0
  h_q _ _ y_tilde := (10 : ℝ) • y_tilde

/-- Assumption A1 holds for Example 1 (`d_t ≡ 0`) via the weighted metric
`V(s₁, s₂) = 8 ‖Δx‖² + ‖Δx̃‖²`. -/
theorem ex1_A1 : AssumptionA1 ex1Plant ex1Kb := by
  rw [assumptionA1_def]; constructor
  · let V : Euc (1 + 1) × Euc (1 + 1) → ℝ := fun p =>
      8 * ‖vecFst (p.1 - p.2)‖ ^ 2 + ‖vecSnd (p.1 - p.2)‖ ^ 2
    have hV_cd : ContDiff ℝ 1 V :=
      (contDiff_const.mul ((contDiff_vecFst.comp (contDiff_fst.sub contDiff_snd)).norm_sq ℝ)).add
        ((contDiff_vecSnd.comp (contDiff_fst.sub contDiff_snd)).norm_sq ℝ)
    refine isContracting_of_weighted_sq (baseClosedLoopSystem ex1Plant ex1Kb) V 1 8 (5 / 8)
      hV_cd zero_lt_one (by norm_num) (by norm_num) (by norm_num) (fun s₁ s₂ => ?_)
      (fun s₁ s₂ r => ?_)
    · dsimp [V]; rw [norm_sq_eq_vecFst_add_vecSnd (s₁ - s₂)]
      exact ⟨by nlinarith [sq_nonneg ‖vecFst (s₁ - s₂)‖],
        by nlinarith [sq_nonneg ‖vecSnd (s₁ - s₂)‖]⟩
    · dsimp only [V]
      rw [baseClosedLoopSystem_f, baseClosedLoopSystem_f, ← vecPair_sub, vecFst_vecPair,
        vecSnd_vecPair]
      dsimp only [ex1Plant, ex1Kb]
      let sx₁ := scalarVec ((1 / 2 : ℝ) * Real.sin (vecFst s₁ 0))
      let sx₂ := scalarVec ((1 / 2 : ℝ) * Real.sin (vecFst s₂ 0))
      let sh₁ := scalarVec ((1 / 2 : ℝ) * Real.sin ((vecFst s₁ - vecSnd s₁) 0))
      let sh₂ := scalarVec ((1 / 2 : ℝ) * Real.sin ((vecFst s₂ - vecSnd s₂) 0))
      have h1 : (sx₁ + (0 + r)) - (sx₂ + (0 + r)) = sx₁ - sx₂ := by abel
      have h2 : ((sx₁ + (0 + r)) - (sh₁ + (0 + r))) - ((sx₂ + (0 + r)) - (sh₂ + (0 + r))) =
          (sx₁ - sx₂) - (sh₁ - sh₂) := by abel
      change 8 * ‖(sx₁ + (0 + r)) - (sx₂ + (0 + r))‖ ^ 2 +
          ‖((sx₁ + (0 + r)) - (sh₁ + (0 + r))) - ((sx₂ + (0 + r)) - (sh₂ + (0 + r)))‖ ^ 2 ≤ _
      rw [h1, h2]
      have hx_le : ‖sx₁ - sx₂‖ ≤ (1 / 2 : ℝ) * ‖vecFst (s₁ - s₂)‖ := by
        rw [vecFst_sub]
        exact norm_scalar_sin_diff_le (by norm_num) (vecFst s₁) (vecFst s₂)
      have hh_le : ‖sh₁ - sh₂‖ ≤
          (1 / 2 : ℝ) * (‖vecFst (s₁ - s₂)‖ + ‖vecSnd (s₁ - s₂)‖) := by
        have hs := norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (vecFst s₁ - vecSnd s₁) (vecFst s₂ - vecSnd s₂)
        have hsub : (vecFst s₁ - vecSnd s₁) - (vecFst s₂ - vecSnd s₂) =
            vecFst (s₁ - s₂) - vecSnd (s₁ - s₂) := by rw [vecFst_sub, vecSnd_sub]; abel
        rw [hsub] at hs
        exact le_trans hs (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
      have herr_le : ‖(sx₁ - sx₂) - (sh₁ - sh₂)‖ ≤
          ‖vecFst (s₁ - s₂)‖ + (1 / 2 : ℝ) * ‖vecSnd (s₁ - s₂)‖ := by
        linarith [norm_sub_le (sx₁ - sx₂) (sh₁ - sh₂)]
      have hsq1 := norm_sq_le_of_norm_le hx_le
      have hsq2 := norm_sq_le_of_norm_le herr_le
      nlinarith [sq_nonneg (2 * ‖vecFst (s₁ - s₂)‖ - ‖vecSnd (s₁ - s₂)‖)]
  · let Tx : System 1 1 (1 + 1) :=
      { f := fun x r => scalarVec ((1 / 2 : ℝ) * Real.sin (x 0)) + r
        h := fun x _ => vecPair x 0 }
    have hTx_lip : IsLipschitzSystem Tx :=
      isLipschitzSystem_of_contractive_step Tx (ρ := 1 / 2) (L_f := 1) (L_h := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun x₁ x₂ r₁ r₂ => by
          dsimp [Tx]
          rw [show (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) + r₁) -
            (scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0)) + r₂) =
            (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) -
              scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0))) + (r₁ - r₂) from by abel]
          linarith [norm_add_le (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) -
              scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0))) (r₁ - r₂),
            norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2) x₁ x₂])
        (fun x₁ x₂ u₁ u₂ => by
          dsimp [Tx]; rw [← vecPair_sub, sub_self, norm_vecPair_zero_right, one_mul]
          exact le_add_of_nonneg_right (norm_nonneg _))
    have htraj_eq : ∀ (s₀ : Euc (1 + 1)) (r : Signal 1) (t : ℕ),
        vecFst ((baseClosedLoopSystem ex1Plant ex1Kb).stateTraj s₀ r t) =
          Tx.stateTraj (vecFst s₀) r t := by
      intro s₀ r t; induction t with
      | zero => simp
      | succ t ih =>
        rw [System.stateTraj_succ, System.stateTraj_succ, baseClosedLoopSystem_f,
          vecFst_vecPair, ih]
        simp [ex1Plant, ex1Kb, Tx]
    have hout_eq : ∀ (s₀ : Euc (1 + 1)) (r : Signal 1),
        (baseClosedLoopSystem ex1Plant ex1Kb).outputTraj s₀ r = Tx.outputTraj (vecFst s₀) r := by
      intro s₀ r; funext t
      rw [System.outputTraj_apply, System.outputTraj_apply, baseClosedLoopSystem_h,
        htraj_eq s₀ r t]
      simp [ex1Kb, Tx]
    obtain ⟨γ, hγ_w⟩ := (isLipschitzSystem_def _).mp hTx_lip
    obtain ⟨hγ_pos, κ, hκ_nn, hlip⟩ := (isLipschitzSystemWith_def _ _).mp hγ_w
    refine (isLipschitzSystem_def _).mpr ⟨γ, (isLipschitzSystemWith_def _ _).mpr
      ⟨hγ_pos, fun p => κ (vecFst p.1, vecFst p.2), fun s₁ s₂ => hκ_nn _ _,
        fun r₁ r₂ s₁ s₂ N => ?_⟩⟩
    rw [hout_eq s₁ r₁, hout_eq s₂ r₂]
    exact hlip r₁ r₂ (vecFst s₁) (vecFst s₂) N

/-- Assumption A2 (observer correctness) holds for Example 1. -/
theorem ex1_A2 : AssumptionA2 ex1Plant ex1Kb :=
  (assumptionA2_def _ _).mpr (fun _ _ => rfl)

/-- Assumption A3 (contracting and Lipschitz observer) holds for Example 1. -/
theorem ex1_A3 : AssumptionA3 ex1Kb := by
  rw [assumptionA3_def]; constructor
  · refine isContracting_of_sq_step ex1Kb.observerSystem (1 / 4) (by norm_num) (by norm_num)
      (fun x₁ x₂ uy => ?_)
    rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
    dsimp [ex1Kb]
    rw [add_sub_add_right_eq_sub]
    have h1 := norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2) x₁ x₂
    nlinarith [norm_sq_le_of_norm_le h1]
  · refine isLipschitzSystem_of_contractive_step ex1Kb.observerSystem
      (ρ := 1 / 2) (L_f := 1) (L_h := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x₁ x₂ uy₁ uy₂ => ?_) (fun _ _ uy₁ uy₂ => by simp [norm_nonneg (uy₁ - uy₂)])
    rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
    dsimp [ex1Kb]
    rw [show (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) + vecFst uy₁) -
        (scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0)) + vecFst uy₂) =
        (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) -
          scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0))) + (vecFst uy₁ - vecFst uy₂) from by abel]
    linarith [norm_add_le (scalarVec ((1 / 2 : ℝ) * Real.sin (x₁ 0)) -
        scalarVec ((1 / 2 : ℝ) * Real.sin (x₂ 0))) (vecFst uy₁ - vecFst uy₂),
      norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2) x₁ x₂,
      vecFst_sub uy₁ uy₂ ▸ norm_vecFst_le (uy₁ - uy₂)]

/-- Assumption A4 (smooth and Lipschitz maps) holds for Example 1. -/
theorem ex1_A4 : AssumptionA4 ex1Plant ex1Kb := by
  rw [assumptionA4_def]
  refine ⟨isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_),
    isLipschitzMap_mk 1 zero_lt_one (fun a b => by simp [ex1Plant]),
    isLipschitzMap_mk 2 (by norm_num) (fun a b => ?_),
    isLipschitzMap_mk 1 zero_lt_one (fun a b => by simp [ex1Kb]),
    fun u_bar => (contDiff_scalar_sin (1 / 2)).add contDiff_const⟩
  · dsimp [ex1Plant]
    rw [show (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) + a.2) -
        (scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0)) + b.2) =
        (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) -
          scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0))) + (a.2 - b.2) from by abel]
    have h1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := le_max_left _ _
    have h2 : ‖a.2 - b.2‖ ≤ ‖a - b‖ := le_max_right _ _
    linarith [norm_add_le (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) -
        scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0))) (a.2 - b.2),
      norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2) a.1 b.1, norm_nonneg (a - b)]
  · dsimp [ex1Kb]
    rw [show (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) + a.2.1) -
        (scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0)) + b.2.1) =
        (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) -
          scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0))) + (a.2.1 - b.2.1) from by abel]
    linarith [norm_add_le (scalarVec ((1 / 2 : ℝ) * Real.sin (a.1 0)) -
        scalarVec ((1 / 2 : ℝ) * Real.sin (b.1 0))) (a.2.1 - b.2.1),
      norm_scalar_sin_diff_le (by norm_num : (0 : ℝ) ≤ 1 / 2) a.1 b.1,
      (norm_triple_proj a b).1, (norm_triple_proj a b).2.1, norm_nonneg (a - b)]

/-- The static Youla gain `ex1Q` (`ũ = 10 ỹ`) is contracting, Lipschitz, and has Lipschitz
maps. -/
theorem ex1_Q_contr_lip_maps :
    IsContracting ex1Q.toSystem ∧ IsLipschitzSystem ex1Q.toSystem ∧ ex1Q.IsLipschitzMaps := by
  have hc : IsContracting ex1Q.toSystem :=
    isContracting_of_sq_step ex1Q.toSystem 0 le_rfl zero_lt_one (fun _ _ _ => by simp [ex1Q])
  have hl : IsLipschitzSystem ex1Q.toSystem :=
    isLipschitzSystem_of_contractive_step ex1Q.toSystem (ρ := 0) (L_f := 0) (L_h := 10)
      le_rfl zero_lt_one le_rfl (by norm_num) (fun _ _ _ _ => by simp [ex1Q])
      (fun x₁ x₂ u₁ u₂ => by
        rw [YoulaParameter.toSystem_h, YoulaParameter.toSystem_h]
        dsimp only [ex1Q]
        rw [← smul_sub, ← vecSnd_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          (le_trans (norm_vecSnd_le _) (le_add_of_nonneg_left (norm_nonneg _))) (by norm_num))
  have hm : ex1Q.IsLipschitzMaps := by
    rw [YoulaParameter.isLipschitzMaps_def]
    refine ⟨isLipschitzMap_mk 1 zero_lt_one (fun a b => by simp [ex1Q]),
      isLipschitzMap_mk 10 (by norm_num) (fun a b => ?_)⟩
    dsimp only [ex1Q]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_triple_proj a b).2.2 (by norm_num)
  exact ⟨hc, hl, hm⟩

/-- **Example 1 (`d_t ≡ 0`, `main.tex` line 301)**:
By Theorem 1 (`thm_forward`), the closed-loop system `youlaClosedLoopSystem ex1Plant ex1Kb ex1Q`
is contracting with transients and Lipschitz. -/
theorem ex1_zero_disturbance_valid :
    IsContractingWithTransients (youlaClosedLoopSystem ex1Plant ex1Kb ex1Q) ∧
    IsLipschitzSystem (youlaClosedLoopSystem ex1Plant ex1Kb ex1Q) :=
  thm_forward ex1Plant ex1Kb ex1Q ex1_A1 ex1_A2 ex1_A3 ex1_A4
    ex1_Q_contr_lip_maps.1 ex1_Q_contr_lip_maps.2.1 ex1_Q_contr_lip_maps.2.2

/-- Disturbed closed-loop system of **Example 1 (`eg:counterexample`, `d_t ≡ 1`)** in `(x, x̂)`
coordinates (`main.tex` lines 293–302):
`x_{t+1} = 0.5 sin(x_t) + 10(x_t - x̂_t) + 1` and `x̂_{t+1} = 0.5 sin(x̂_t) + 10(x_t - x̂_t)`. -/
noncomputable def ex1DisturbedSystem : System (1 + 1) 1 1 where
  f s _ :=
    let x := vecFst s; let x_hat := vecSnd s
    let u_tilde := (10 : ℝ) • (x - x_hat)
    vecPair (scalarVec ((1 / 2 : ℝ) * Real.sin (x 0)) + u_tilde + scalarVec 1)
      (scalarVec ((1 / 2 : ℝ) * Real.sin (x_hat 0)) + u_tilde)
  h s _ := vecFst s

/-- Simp unfolding of the state-transition map of `ex1DisturbedSystem`. -/
@[simp]
theorem ex1DisturbedSystem_f (s : Euc (1 + 1)) (r : Euc 1) :
    ex1DisturbedSystem.f s r =
      vecPair (scalarVec ((1 / 2 : ℝ) * Real.sin (vecFst s 0)) +
          (10 : ℝ) • (vecFst s - vecSnd s) + scalarVec 1)
        (scalarVec ((1 / 2 : ℝ) * Real.sin (vecSnd s 0)) +
          (10 : ℝ) • (vecFst s - vecSnd s)) := by rfl

private noncomputable def ex1ErrStep (z e : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sin (z + e) - Real.sin z) + 1

private theorem ex1ErrStep_contr (z : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (ex1ErrStep z) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr (fun e₁ e₂ => ?_)⟩
  simp only [ex1ErrStep, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  calc |((1 / 2 : ℝ) * (Real.sin (z + e₁) - Real.sin z) + 1) -
          ((1 / 2 : ℝ) * (Real.sin (z + e₂) - Real.sin z) + 1)|
      = |(1 / 2 : ℝ) * (Real.sin (z + e₁) - Real.sin (z + e₂))| := by congr 1; ring
    _ = (1 / 2 : ℝ) * |Real.sin (z + e₁) - Real.sin (z + e₂)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * |(z + e₁) - (z + e₂)| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * |e₁ - e₂| := by congr 2; ring

private noncomputable def ex1ErrEq (z : ℝ) : ℝ :=
  ContractingWith.fixedPoint (ex1ErrStep z) (ex1ErrStep_contr z)

private theorem ex1ErrEq_fixed (z : ℝ) :
    (1 / 2 : ℝ) * (Real.sin (z + ex1ErrEq z) - Real.sin z) + 1 = ex1ErrEq z :=
  ContractingWith.fixedPoint_isFixedPt (ex1ErrStep_contr z)

private theorem ex1ErrEq_bounds (z : ℝ) : 0 ≤ ex1ErrEq z ∧ ex1ErrEq z ≤ 2 := by
  have h := ex1ErrEq_fixed z
  have h1 := Real.sin_le_one (z + ex1ErrEq z)
  have h2 := Real.neg_one_le_sin (z + ex1ErrEq z)
  have h3 := Real.sin_le_one z
  have h4 := Real.neg_one_le_sin z
  exact ⟨by linarith, by linarith⟩

private theorem ex1ErrEq_lipschitz (z₁ z₂ : ℝ) :
    |ex1ErrEq z₁ - ex1ErrEq z₂| ≤ 2 * |z₁ - z₂| := by
  have h1 := ex1ErrEq_fixed z₁
  have h2 := ex1ErrEq_fixed z₂
  have hdiff : ex1ErrEq z₁ - ex1ErrEq z₂ =
      (1 / 2 : ℝ) * (Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂)) -
        (1 / 2 : ℝ) * (Real.sin z₁ - Real.sin z₂) := by linarith
  have hs1 : |Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂)| ≤
      |z₁ - z₂| + |ex1ErrEq z₁ - ex1ErrEq z₂| := by
    calc |Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂)|
        ≤ |(z₁ + ex1ErrEq z₁) - (z₂ + ex1ErrEq z₂)| := Real.abs_sin_sub_sin_le _ _
      _ = |(z₁ - z₂) + (ex1ErrEq z₁ - ex1ErrEq z₂)| := by congr 1; ring
      _ ≤ |z₁ - z₂| + |ex1ErrEq z₁ - ex1ErrEq z₂| := abs_add_le _ _
  have hs2 := Real.abs_sin_sub_sin_le z₁ z₂
  have habs : |ex1ErrEq z₁ - ex1ErrEq z₂| ≤
      (1 / 2 : ℝ) * (|z₁ - z₂| + |ex1ErrEq z₁ - ex1ErrEq z₂|) + (1 / 2 : ℝ) * |z₁ - z₂| := by
    calc |ex1ErrEq z₁ - ex1ErrEq z₂|
        = |(1 / 2 : ℝ) * (Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂)) -
            (1 / 2 : ℝ) * (Real.sin z₁ - Real.sin z₂)| := by rw [← hdiff]
      _ ≤ |(1 / 2 : ℝ) * (Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂))| +
            |(1 / 2 : ℝ) * (Real.sin z₁ - Real.sin z₂)| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |Real.sin (z₁ + ex1ErrEq z₁) - Real.sin (z₂ + ex1ErrEq z₂)| +
            (1 / 2 : ℝ) * |Real.sin z₁ - Real.sin z₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (|z₁ - z₂| + |ex1ErrEq z₁ - ex1ErrEq z₂|) + (1 / 2 : ℝ) * |z₁ - z₂| :=
          add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
            (mul_le_mul_of_nonneg_left hs2 (by norm_num))
  linarith

private theorem continuous_ex1ErrEq : Continuous ex1ErrEq := by
  have hlip : LipschitzWith (2 : ℝ≥0) ex1ErrEq := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simpa [Real.dist_eq] using ex1ErrEq_lipschitz z₁ z₂
  exact hlip.continuous

private noncomputable def ex1EqFunc (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin z + 10 * ex1ErrEq z - z

private theorem ex1_isEquilibrium_of_root {z : ℝ} (hz : ex1EqFunc z = 0) (r : Euc 1) :
    ex1DisturbedSystem.f (vecPair (scalarVec (z + ex1ErrEq z)) (scalarVec z)) r =
      vecPair (scalarVec (z + ex1ErrEq z)) (scalarVec z) := by
  rw [ex1DisturbedSystem_f, vecFst_vecPair, vecSnd_vecPair, scalarVec_apply, scalarVec_apply]
  have hsmul : (10 : ℝ) • (scalarVec (z + ex1ErrEq z) - scalarVec z) =
      scalarVec (10 * ex1ErrEq z) := by
    rw [← scalarVec_sub, ← scalarVec_smul]; congr 1; ring
  rw [hsmul, ← scalarVec_add, ← scalarVec_add, ← scalarVec_add]
  have hfixed := ex1ErrEq_fixed z
  have hz' : (1 / 2 : ℝ) * Real.sin z + 10 * ex1ErrEq z = z := by
    dsimp [ex1EqFunc] at hz; linarith
  have h1 : (1 / 2 : ℝ) * Real.sin (z + ex1ErrEq z) + 10 * ex1ErrEq z + 1 = z + ex1ErrEq z := by
    linarith
  rw [h1, hz']

private theorem sin_three_pi : Real.sin (3 * Real.pi) = 0 := by
  rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]

private theorem sin_four_pi : Real.sin (4 * Real.pi) = 0 := by
  rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_two_pi]

private theorem sin_five_pi : Real.sin (5 * Real.pi) = 0 := by
  rw [show (5 : ℝ) * Real.pi = 4 * Real.pi + Real.pi by ring, Real.sin_add_pi, sin_four_pi,
    neg_zero]

private theorem ex1ErrEq_gt_seven_fifths_at_even_pi {z : ℝ}
    (hsin_z : Real.sin z = 0) (hsin_add : ∀ e : ℝ, Real.sin (z + e) = Real.sin e) :
    (7 / 5 : ℝ) < ex1ErrEq z := by
  have hfix := ex1ErrEq_fixed z
  rw [hsin_z, hsin_add, sub_zero] at hfix
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he_gt_one : 1 < ex1ErrEq z := by
    by_contra hle; push Not at hle
    have he_ge := (ex1ErrEq_bounds z).1
    have he_pos : 0 < ex1ErrEq z := by
      by_contra hz0
      have he0 : ex1ErrEq z = 0 := le_antisymm (not_lt.mp hz0) he_ge
      rw [he0, Real.sin_zero] at hfix; norm_num at hfix
    have hsin_pos : 0 < Real.sin (ex1ErrEq z) :=
      Real.sin_pos_of_pos_of_lt_pi he_pos (by linarith)
    linarith
  by_contra hle; push Not at hle
  have hsin1 : (5 / 6 : ℝ) < Real.sin 1 := by
    have h1 := Real.sin_gt_sub_cube (zero_lt_one : (0 : ℝ) < 1)
    linarith
  have hmono : Real.sin 1 ≤ Real.sin (ex1ErrEq z) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (le_of_lt he_gt_one)
  linarith

private theorem ex1ErrEq_lt_seven_tenths_at_odd_pi {z : ℝ}
    (hsin_z : Real.sin z = 0) (hsin_add : ∀ e : ℝ, Real.sin (z + e) = -Real.sin e) :
    ex1ErrEq z < (7 / 10 : ℝ) := by
  have hfix := ex1ErrEq_fixed z
  rw [hsin_z, hsin_add, sub_zero] at hfix
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he_lt_one : ex1ErrEq z < 1 := by
    by_contra hge; push Not at hge
    have he_le := (ex1ErrEq_bounds z).2
    have hsin_pos : 0 < Real.sin (ex1ErrEq z) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  by_contra hge; push Not at hge
  have hsin7 : (64 / 100 : ℝ) < Real.sin (7 / 10 : ℝ) := by
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 10)
    linarith
  have hmono : Real.sin (7 / 10 : ℝ) ≤ Real.sin (ex1ErrEq z) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hge
  linarith

/-- **Example 1 (`d_t ≡ 1`, Multiple Equilibria, `main.tex` lines 301–302)**:
Under constant disturbance `d_t ≡ 1`, `ex1DisturbedSystem` admits at least **three distinct
fixed points** `s₁, s₂, s₃ ∈ ℝ^{1+1}` with `x̂₁ ∈ (0, 3π)`, `x̂₂ ∈ (3π, 4π)`, `x̂₃ ∈ (4π, 5π)`. -/
theorem ex1_disturbed_three_equilibria :
    ∃ s₁ s₂ s₃ : Euc (1 + 1),
      s₁ ≠ s₂ ∧ s₂ ≠ s₃ ∧ s₁ ≠ s₃ ∧
      (∀ r : Euc 1, ex1DisturbedSystem.f s₁ r = s₁) ∧
      (∀ r : Euc 1, ex1DisturbedSystem.f s₂ r = s₂) ∧
      (∀ r : Euc 1, ex1DisturbedSystem.f s₃ r = s₃) := by
  have hcont : Continuous ex1EqFunc :=
    ((continuous_const.mul Real.continuous_sin).add
      (continuous_const.mul continuous_ex1ErrEq)).sub continuous_id
  have he0 : (7 / 5 : ℝ) < ex1ErrEq 0 :=
    ex1ErrEq_gt_seven_fifths_at_even_pi Real.sin_zero (fun e => by rw [zero_add])
  have he3 : ex1ErrEq (3 * Real.pi) < (7 / 10 : ℝ) :=
    ex1ErrEq_lt_seven_tenths_at_odd_pi sin_three_pi (fun e => by
      rw [show 3 * Real.pi + e = (e + Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi])
  have he4 : (7 / 5 : ℝ) < ex1ErrEq (4 * Real.pi) :=
    ex1ErrEq_gt_seven_fifths_at_even_pi sin_four_pi (fun e => by
      rw [show 4 * Real.pi + e = (e + 2 * Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi])
  have he5 : ex1ErrEq (5 * Real.pi) < (7 / 10 : ℝ) :=
    ex1ErrEq_lt_seven_tenths_at_odd_pi sin_five_pi (fun e => by
      rw [show 5 * Real.pi + e = ((e + Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_pi])
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hF0 : 0 < ex1EqFunc 0 := by dsimp [ex1EqFunc]; rw [Real.sin_zero]; linarith
  have hF3 : ex1EqFunc (3 * Real.pi) < 0 := by dsimp [ex1EqFunc]; rw [sin_three_pi]; linarith
  have hF4 : 0 < ex1EqFunc (4 * Real.pi) := by dsimp [ex1EqFunc]; rw [sin_four_pi]; linarith
  have hF5 : ex1EqFunc (5 * Real.pi) < 0 := by dsimp [ex1EqFunc]; rw [sin_five_pi]; linarith
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ 3 * Real.pi)
    hcont.continuousOn ⟨le_of_lt hF3, le_of_lt hF0⟩
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Icc (by linarith : 3 * Real.pi ≤ 4 * Real.pi)
    hcont.continuousOn ⟨le_of_lt hF3, le_of_lt hF4⟩
  obtain ⟨z₃, hz₃_mem, hz₃_eq⟩ := intermediate_value_Icc' (by linarith : 4 * Real.pi ≤ 5 * Real.pi)
    hcont.continuousOn ⟨le_of_lt hF5, le_of_lt hF4⟩
  have hz₁_lt_3 : z₁ < 3 * Real.pi :=
    lt_of_le_of_ne hz₁_mem.2 (fun h => by rw [h] at hz₁_eq; linarith)
  have hz₂_gt_3 : 3 * Real.pi < z₂ :=
    lt_of_le_of_ne hz₂_mem.1 (fun h => by rw [← h] at hz₂_eq; linarith)
  have hz₂_lt_4 : z₂ < 4 * Real.pi :=
    lt_of_le_of_ne hz₂_mem.2 (fun h => by rw [h] at hz₂_eq; linarith)
  have hz₃_gt_4 : 4 * Real.pi < z₃ :=
    lt_of_le_of_ne hz₃_mem.1 (fun h => by rw [← h] at hz₃_eq; linarith)
  let mkState (z : ℝ) : Euc (1 + 1) := vecPair (scalarVec (z + ex1ErrEq z)) (scalarVec z)
  have hne_of_lt {a b : ℝ} (hab : a < b) : mkState a ≠ mkState b := fun heq => by
    have h1 : (vecSnd (mkState a)) 0 = (vecSnd (mkState b)) 0 := by rw [heq]
    simp only [mkState, vecSnd_vecPair, scalarVec_apply] at h1
    linarith
  exact ⟨mkState z₁, mkState z₂, mkState z₃,
    hne_of_lt (lt_trans hz₁_lt_3 hz₂_gt_3),
    hne_of_lt (lt_trans hz₂_lt_4 hz₃_gt_4),
    hne_of_lt (lt_trans (lt_trans hz₁_lt_3 hz₂_gt_3) (lt_trans hz₂_lt_4 hz₃_gt_4)),
    ex1_isEquilibrium_of_root hz₁_eq,
    ex1_isEquilibrium_of_root hz₂_eq,
    ex1_isEquilibrium_of_root hz₃_eq⟩

/-- **Example 1 (`d_t ≡ 1`, Non-Contraction, `main.tex` line 302)**:
Because `ex1DisturbedSystem` has multiple distinct equilibria, it is neither contracting with
transients (`¬ IsContractingWithTransients`) nor contracting (`¬ IsContracting`). -/
theorem ex1_disturbed_not_contracting :
    ¬ IsContractingWithTransients ex1DisturbedSystem ∧ ¬ IsContracting ex1DisturbedSystem := by
  have hnot_trans : ¬ IsContractingWithTransients ex1DisturbedSystem := by
    intro htr_ex
    obtain ⟨α, hα_tr⟩ := (isContractingWithTransients_def _).mp htr_ex
    obtain ⟨hα₀, hα₁, β, _, htr⟩ := (isContractingWithTransientsAt_def _ _).mp hα_tr
    obtain ⟨s₁, s₂, _, hne, _, _, hf₁, hf₂, _⟩ := ex1_disturbed_three_equilibria
    have hst₁ (t : ℕ) : ex1DisturbedSystem.stateTraj s₁ 0 t = s₁ := by
      induction t with | zero => simp | succ t ih => rw [System.stateTraj_succ, ih, hf₁]
    have hst₂ (t : ℕ) : ex1DisturbedSystem.stateTraj s₂ 0 t = s₂ := by
      induction t with | zero => simp | succ t ih => rw [System.stateTraj_succ, ih, hf₂]
    have hpos : 0 < ‖s₁ - s₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlim : Filter.Tendsto (fun t : ℕ => β (s₁, s₂) * α ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).const_mul (β (s₁, s₂))
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    have hb := htr 0 s₁ s₂ t
    rw [hst₁ t, hst₂ t] at hb
    exact not_lt_of_ge hb ht
  exact ⟨hnot_trans, fun hcontr => hnot_trans hcontr.isContractingWithTransients⟩

/-- Under constant input `(r, d_x, d_y) ≡ (0, 1, 0)`, the actual disturbed Youla closed-loop
system `youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q` reduces on `(s, 0)` directly to
`ex1DisturbedSystem.f s 0`. -/
theorem ex1_youlaDisturbedClosedLoop_f_eq (s : Euc (1 + 1)) :
    (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).f (vecPair s (0 : Euc 0))
        (vecTriple 0 (scalarVec 1) 0) =
      vecPair (ex1DisturbedSystem.f s 0) (0 : Euc 0) := by
  rw [youlaDisturbedClosedLoopSystem_f, ex1DisturbedSystem_f, vecTriple_def]
  simp [ex1Plant, ex1Kb, ex1Q]

/-- **Example 1 (`d_t ≡ 1`, Multiple Equilibria on `youlaDisturbedClosedLoopSystem`)**:
Under constant disturbance input `w ≡ (0, 1, 0)`, the disturbed Youla closed-loop system
`youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q` admits at least three distinct equilibria. -/
theorem ex1_youlaDisturbedClosedLoop_three_equilibria :
    ∃ z₁ z₂ z₃ : Euc (1 + 1 + 0),
      z₁ ≠ z₂ ∧ z₂ ≠ z₃ ∧ z₁ ≠ z₃ ∧
      (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).f z₁
        (vecTriple 0 (scalarVec 1) 0) = z₁ ∧
      (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).f z₂
        (vecTriple 0 (scalarVec 1) 0) = z₂ ∧
      (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).f z₃
        (vecTriple 0 (scalarVec 1) 0) = z₃ := by
  obtain ⟨s₁, s₂, s₃, h12, h23, h13, hf₁, hf₂, hf₃⟩ := ex1_disturbed_three_equilibria
  have hinj : ∀ a b : Euc (1 + 1), a ≠ b → vecPair a (0 : Euc 0) ≠ vecPair b (0 : Euc 0) :=
    fun a b hab heq => hab (by simpa using congrArg vecFst heq)
  exact ⟨vecPair s₁ 0, vecPair s₂ 0, vecPair s₃ 0, hinj _ _ h12, hinj _ _ h23, hinj _ _ h13,
    by rw [ex1_youlaDisturbedClosedLoop_f_eq, hf₁ 0],
    by rw [ex1_youlaDisturbedClosedLoop_f_eq, hf₂ 0],
    by rw [ex1_youlaDisturbedClosedLoop_f_eq, hf₃ 0]⟩

/-- **Example 1 (`eg:counterexample`, Non-Contraction of `youlaDisturbedClosedLoopSystem`)**:
Because `youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q` has three distinct equilibria under
the constant disturbance `(r, d_x, d_y) ≡ (0, 1, 0)`, it is neither contracting with transients
nor contracting (even though Assumptions A1–A4 hold and `ex1Q` is contracting and Lipschitz). -/
theorem ex1_youlaDisturbedClosedLoop_not_contracting :
    ¬ IsContractingWithTransients (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q) ∧
    ¬ IsContracting (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q) := by
  have hnot_trans :
      ¬ IsContractingWithTransients (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q) := by
    intro htr_ex
    obtain ⟨α, hα_tr⟩ := (isContractingWithTransients_def _).mp htr_ex
    obtain ⟨hα₀, hα₁, β, _, htr⟩ := (isContractingWithTransientsAt_def _ _).mp hα_tr
    obtain ⟨z₁, z₂, _, hne, _, _, hf₁, hf₂, _⟩ := ex1_youlaDisturbedClosedLoop_three_equilibria
    let w : Signal (1 + 1 + 1) := fun _ => vecTriple 0 (scalarVec 1) 0
    have hst₁ (t : ℕ) :
        (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).stateTraj z₁ w t = z₁ := by
      induction t with | zero => simp | succ t ih => rw [System.stateTraj_succ, ih, hf₁]
    have hst₂ (t : ℕ) :
        (youlaDisturbedClosedLoopSystem ex1Plant ex1Kb ex1Q).stateTraj z₂ w t = z₂ := by
      induction t with | zero => simp | succ t ih => rw [System.stateTraj_succ, ih, hf₂]
    have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlim : Filter.Tendsto (fun t : ℕ => β (z₁, z₂) * α ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).const_mul (β (z₁, z₂))
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    have hb := htr w z₁ z₂ t
    rw [hst₁ t, hst₂ t] at hb
    exact not_lt_of_ge hb ht
  exact ⟨hnot_trans, fun hcontr => hnot_trans hcontr.isContractingWithTransients⟩

end Papers.arxiv_2304_06193
