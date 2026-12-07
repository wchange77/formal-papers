module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.Comparison

/-!
# Tracking and Synchronization Error Robustness Analysis

This module formalizes Sections 5.2–5.3, Theorem 3.2, Theorem 3.3, and the zero-disturbance
exponential decay remarks from Section 3.2 of Yongchun Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang,
*Robust synchronization for multi-agent systems governed by PDEs with observable and unobservable
disturbances* (`arXiv:2605.19992v1`): weighted $C([0, T])$ helpers, cyclic $N$-agent recursion,
tracking and synchronization robustness bounds (`theorem_3_2_tracking_error_bound`,
`theorem_3_3_sync_error_bound_repaired`, `theorem_3_3_sync_error_bound_uniform`), and
zero-disturbance exponential decay (`theorem_3_2_exp_decay_of_zero_disturbance`,
`theorem_3_3_exp_decay_of_zero_disturbance`).

## Main declarations

* `Papers.arxiv_2605_19992.normC0T_exp_add_le`, `normC0T_exp_linear_le`, `normC0T_exp_eval_le`
* `Papers.arxiv_2605_19992.cyclic_agent_recursion`
* `Papers.arxiv_2605_19992.tracking_error_weighted_step_bound`,
  `tracking_error_boundary_weighted_bound`, `tracking_error_weighted_bound`,
  `theorem_3_2_tracking_error_bound`
* `Papers.arxiv_2605_19992.sync_error_weighted_step_bound`,
  `sync_error_boundary_weighted_bound`, `sync_error_weighted_bound`,
  `theorem_3_3_sync_error_bound_repaired`, `theorem_3_3_sync_error_bound_uniform`
* `Papers.arxiv_2605_19992.calD_eq_zero_of_zero_disturbance`,
  `tildeCalD_eq_zero_of_zero_disturbance`, `theorem_3_2_exp_decay_of_zero_disturbance`,
  `theorem_3_3_exp_decay_of_zero_disturbance`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 3.2 (Theorem 3.2, Remark at line 585) and Subsections
  5.2–5.3 (lines 1317–1505).

## Formalization Notes

* Equation (15) writes $\widetilde{\mathcal{C}}_i$ instead of
  $\max_r \widetilde{\mathcal{C}}_r$; `theorem_3_3_sync_error_bound_repaired` proves the repaired
  bound and `theorem_3_3_sync_error_bound_uniform` recovers Equation (15) for uniform gains. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Weighted $C([0, T])$ norm helpers and cyclic agent recursion -/

private lemma abs_exp_mul_le_normC0T (T σ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    |Real.exp (σ * s) * g s| ≤ normC0T T (fun t ↦ Real.exp (σ * t) * g t) :=
  abs_le_normC0T
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hg.mono fun _ ht ↦ ht.1)) hs

private lemma continuousOn_exp_mul_qBarTau (T σ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) qBarInfty) :
    ContinuousOn (Function.uncurry (fun x s ↦ Real.exp (σ * s) * f x s)) (qBarTau T) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
    (hf.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

/-- Weighted triangle inequality $\|e^{\sigma \cdot} (c g_1 + g_2)\|_{C([0, T])} \le |c|
\|e^{\sigma \cdot} g_1\|_{C([0, T])} + \|e^{\sigma \cdot} g_2\|_{C([0, T])}$. -/
theorem normC0T_exp_linear_le {T : ℝ} (hT : 0 ≤ T) (σ c : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Ici 0)) (hg₂ : ContinuousOn g₂ (Ici 0)) :
    normC0T T (fun s ↦ Real.exp (σ * s) * (c * g₁ s + g₂ s)) ≤
      |c| * normC0T T (fun s ↦ Real.exp (σ * s) * g₁ s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * g₂ s) := by
  apply normC0T_le hT; intro s hs
  rw [show Real.exp (σ * s) * (c * g₁ s + g₂ s) =
    c * (Real.exp (σ * s) * g₁ s) + Real.exp (σ * s) * g₂ s by ring]
  have htri := abs_add_le (c * (Real.exp (σ * s) * g₁ s)) (Real.exp (σ * s) * g₂ s)
  rw [abs_mul] at htri
  nlinarith [abs_nonneg c, abs_exp_mul_le_normC0T T σ hg₁ hs, abs_exp_mul_le_normC0T T σ hg₂ hs]

/-- Weighted triangle inequality $\|e^{\sigma \cdot} (g_1 + g_2)\|_{C([0, T])} \le
\|e^{\sigma \cdot} g_1\|_{C([0, T])} + \|e^{\sigma \cdot} g_2\|_{C([0, T])}$. -/
theorem normC0T_exp_add_le {T : ℝ} (hT : 0 ≤ T) (σ : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Ici 0)) (hg₂ : ContinuousOn g₂ (Ici 0)) :
    normC0T T (fun s ↦ Real.exp (σ * s) * (g₁ s + g₂ s)) ≤
      normC0T T (fun s ↦ Real.exp (σ * s) * g₁ s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * g₂ s) := by
  simpa only [one_mul, abs_one] using normC0T_exp_linear_le hT σ 1 hg₁ hg₂

/-- Pointwise spatial evaluation bound in the weighted $C([0, T])$ norm from uniform-in-time
$C([0, 1])$ bounds. -/
theorem normC0T_exp_eval_le {T : ℝ} (hT : 0 ≤ T) (σ : ℝ) {w : ℝ → ℝ → ℝ}
    (hw : IsClassicalParabolicField w) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) T, normC01 (fun y ↦ Real.exp (σ * s) * w y s) ≤ B) :
    normC0T T (fun s ↦ Real.exp (σ * s) * w x s) ≤ B := by
  apply normC0T_le hT; intro s hs
  have hslice : ContinuousOn (fun y ↦ Real.exp (σ * s) * w y s) (Icc 0 1) :=
    continuousOn_const.mul (hw.continuousOn_slice hs.1)
  exact (abs_le_normC01 hslice hx).trans (hB s hs)

private lemma cyclic_recursion_steps {N : ℕ} [NeZero N] (P : MASParams N)
    (j : Fin N) (X B : ℕ → ℝ)
    (hstep : ∀ m : ℕ, X m ≤ B m + (P.k (shiftAgent j m) / P.l) * X (m + 1)) (M : ℕ) :
    X 0 ≤ (∑ m ∈ Finset.range M,
        ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) / P.l ^ m) * B m) +
      ((∏ r ∈ Finset.range M, P.k (shiftAgent j r)) / P.l ^ M) * X M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_succ]
    have hcoeff_nn : 0 ≤ (∏ r ∈ Finset.range M, P.k (shiftAgent j r)) / P.l ^ M :=
      div_nonneg (Finset.prod_nonneg fun _ _ ↦ (P.k_pos _).le) (pow_nonneg P.l_pos.le M)
    have hmul := mul_le_mul_of_nonneg_left (hstep M) hcoeff_nn
    linarith [show ((∏ r ∈ Finset.range M, P.k (shiftAgent j r)) / P.l ^ M) *
      (B M + (P.k (shiftAgent j M) / P.l) * X (M + 1)) =
      ((∏ r ∈ Finset.range M, P.k (shiftAgent j r)) / P.l ^ M) * B M +
      (((∏ r ∈ Finset.range M, P.k (shiftAgent j r)) * P.k (shiftAgent j M)) /
        (P.l ^ M * P.l)) * X (M + 1) by ring]

/-- Cyclic $N$-agent recursion bound for the boundary gain parameters. -/
theorem cyclic_agent_recursion {N : ℕ} [NeZero N] (P : MASParams N)
    (X : Fin N → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ i : Fin N, X i ≤ A + (P.k i / P.l) * X (prevAgent i)) (i : Fin N) :
    X i ≤ P.calC i * A := by
  have hrec := cyclic_recursion_steps P i (fun m ↦ X (shiftAgent i m)) (fun _ ↦ A)
    (fun m ↦ by rw [shiftAgent_succ]; exact hstep (shiftAgent i m)) N
  simp only [shiftAgent_zero, shiftAgent_self, ← Finset.sum_mul] at hrec
  rw [← P.calMCyclic_def i, P.prod_shiftAgent_k i, ← P.calN_eq_div_pow] at hrec
  have hM := mul_le_mul_of_nonneg_right (P.calMCyclic_le_calM i) hA
  rw [P.calC_def, div_mul_eq_mul_div, le_div_iff₀' P.one_sub_calN_pos]
  linarith

/-! ### Section 2: Section 5.2 — Tracking error robustness analysis -/

private lemma continuousOn_slice_x {w : ℝ → ℝ → ℝ} (hw : IsClassicalParabolicField w)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s ↦ w x s) (Ici 0) :=
  hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx, hs⟩

private lemma normC0T_exp_observerError_zero_le {N : ℕ} (P : MASParams N)
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ}
    (hsol : IsObserverErrorSolution P qTilde f qTilde₀)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    {σ T : ℝ} (hσ : σ < P.lam) (hT : 0 ≤ T) :
    normC0T T (fun s ↦ Real.exp (σ * s) * qTilde 0 s) ≤
      normC01 qTilde₀ +
        (1 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * f x s) :=
  normC0T_exp_eval_le hT σ hsol.regularity ⟨le_rfl, zero_le_one⟩ fun _ hs ↦
    (observer_error_weighted_max_bound P hsol hf hσ hs.1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (normCQt_mono hs.1 hs.2 (continuousOn_exp_mul_qBarTau T σ hf))
        (div_nonneg zero_le_one (sub_pos.mpr hσ).le)) _)

private lemma calE_le_calD_of_closedLoop {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    {σ t : ℝ} (ht : 0 ≤ t) (hσ0 : 0 ≤ σ) (hσlam : σ < P.lam) :
    Real.exp (-σ * t) * calE P σ f d₀ d₁ t ≤ calD P σ f d₀ d₁ t :=
  exp_neg_mul_calE_le_calD P ht hσ0 hσlam
    (fun r ↦ (hcl.agent_sol r).continuousOn_f.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
    (fun r ↦ (hcl.continuousOn_d₀ r).mono fun _ hs ↦ hs.1)
    (fun r ↦ (hcl.continuousOn_d₁ r).mono fun _ hs ↦ hs.1)

private lemma tildeCalE_le_tildeCalD_of_closedLoop {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    {σ t : ℝ} (ht : 0 ≤ t) (hσ0 : 0 ≤ σ) (hσlam : σ < P.lam) :
    Real.exp (-σ * t) * tildeCalE P σ f d₀ d₁ t ≤ tildeCalD P σ f d₀ d₁ t :=
  exp_neg_mul_tildeCalE_le_tildeCalD P ht hσ0 hσlam
    (fun r ↦ (hcl.agent_sol r).continuousOn_f.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
    (fun r ↦ (hcl.continuousOn_d₀ r).mono fun _ hs ↦ hs.1)
    (fun r ↦ (hcl.continuousOn_d₁ r).mono fun _ hs ↦ hs.1)

/-- Single-step weighted tracking error bound (Equations (49) and (51) in Section 5.2). -/
theorem tracking_error_weighted_step_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * trackingError u uRef i x t) ≤
      normC01 (trackingErrorInit u₀ uRef₀ i) +
        normC01 (observerErrorInit u₀ v₀ qHat₀ i) +
        (2 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s) +
        (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * d₁ i s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * d₀ i s) +
        (P.k i / P.l) * normC0T T
          (fun s ↦ Real.exp (σ * s) * trackingError u uRef (prevAgent i) 1 s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have htr := hcl.toIsTrackingErrorSolution
  have hobs := hcl.toIsObserverErrorSolution i
  have hfi := (hcl.agent_sol i).continuousOn_f
  let b₀ : ℝ → ℝ := fun s ↦ observerErrorField u v qHat i 0 s + d₀ i s
  let b₁ : ℝ → ℝ := fun s ↦ P.k i * trackingError u uRef (prevAgent i) 1 s + d₁ i s
  have hq0_time := continuousOn_slice_x hobs.regularity ⟨le_rfl, zero_le_one⟩
  have hu1_time := continuousOn_slice_x (htr.regularity (prevAgent i)) ⟨zero_le_one, le_rfl⟩
  have hbc0 : ∀ s : ℝ, 0 < s → trackingError u uRef i 0 s = b₀ s := fun s hs ↦ by
    rw [htr.bc_left i s hs]
    dsimp [b₀]; linarith [hcl.q_sub_qHat_zero_eq_observerErrorField_zero i hs]
  have hbc1 : ∀ s : ℝ, 0 < s →
      partialX (trackingError u uRef i) 1 s = -P.l * trackingError u uRef i 1 s + b₁ s :=
    fun s hs ↦ by rw [htr.bc_right i s hs]; dsimp [b₁]; ring
  have hmain := mixed_dirichlet_robin_weighted_bound P (htr.regularity i) hfi
    (hq0_time.add (hcl.continuousOn_d₀ i))
    ((continuousOn_const.mul hu1_time).add (hcl.continuousOn_d₁ i))
    (htr.pde i) hbc0 hbc1 (htr.ic i) hσ ht
  have hb₀_add := normC0T_exp_add_le hT σ hq0_time (hcl.continuousOn_d₀ i)
  have hq0_bd := normC0T_exp_observerError_zero_le P hobs hfi hσ hT
  have hb₁_lin := mul_le_mul_of_nonneg_left
    (normC0T_exp_linear_le hT σ (P.k i) hu1_time (hcl.continuousOn_d₁ i))
    (div_nonneg zero_le_one P.l_pos.le)
  rw [abs_of_pos (P.k_pos i), mul_add, ← mul_assoc,
    show (1 / P.l) * P.k i = P.k i / P.l by ring] at hb₁_lin
  dsimp [b₀, b₁] at hmain
  have h2div : ∀ A : ℝ, (1 / (P.lam - σ)) * A + (1 / (P.lam - σ)) * A = (2 / (P.lam - σ)) * A :=
    fun A ↦ by ring
  linarith [h2div (normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s))]

private lemma tracking_error_step_le_calE {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (j : Fin N) {σ s T : ℝ} (hσ : σ < P.lam) (hs : s ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * s) * trackingError u uRef j x s) ≤
      calE P σ f d₀ d₁ T +
        (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
          maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) +
        (P.k j / P.l) * normC0T T
          (fun t ↦ Real.exp (σ * t) * trackingError u uRef (prevAgent j) 1 t) := by
  have hstep := tracking_error_weighted_step_bound P hcl j hσ hs
  have hlamσ : 0 ≤ P.lam - σ := (sub_pos.mpr hσ).le
  have h1 := le_maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) j
  have h2 := le_maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)) j
  have h3 := mul_le_mul_of_nonneg_left
    (le_maxAgent (fun r ↦ normCQt T (fun x t ↦ Real.exp (σ * t) * f r x t)) j)
    (div_nonneg zero_le_two hlamσ)
  have h4 := mul_le_mul_of_nonneg_left
    (le_maxAgent (fun r ↦ normC0T T (fun t ↦ Real.exp (σ * t) * d₁ r t)) j)
    (div_nonneg zero_le_one P.l_pos.le)
  have h5 := le_maxAgent (fun r ↦ normC0T T (fun t ↦ Real.exp (σ * t) * d₀ r t)) j
  rw [calE_def]; linarith

/-- Right-boundary weighted tracking error bound (Equation (54) in Section 5.2). -/
theorem tracking_error_boundary_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ T : ℝ} (hσ : σ < P.lam) (hT : 0 ≤ T) :
    normC0T T (fun s ↦ Real.exp (σ * s) * trackingError u uRef i 1 s) ≤
      P.calC i * calE P σ f d₀ d₁ T +
        P.calC i * (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
          maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) := by
  let X : Fin N → ℝ := fun r ↦ normC0T T (fun s ↦ Real.exp (σ * s) * trackingError u uRef r 1 s)
  let A : ℝ := calE P σ f d₀ d₁ T +
    (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
      maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))
  have hA_nn : 0 ≤ A := add_nonneg (calE_nonneg P hσ f d₀ d₁ T)
    (add_nonneg (maxAgent_nonneg fun _ ↦ normC01_nonneg _)
      (maxAgent_nonneg fun _ ↦ normC01_nonneg _))
  have htr := hcl.toIsTrackingErrorSolution
  have hrec := cyclic_agent_recursion P X hA_nn (fun j ↦
    normC0T_exp_eval_le hT σ (htr.regularity j) ⟨zero_le_one, le_rfl⟩ fun _ hs ↦
      tracking_error_step_le_calE P hcl j hσ hs) i
  dsimp [X, A] at hrec; linarith

/-- Exponentially weighted tracking error bound (Equation (55) in Section 5.2). -/
theorem tracking_error_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * trackingError u uRef i x t) ≤
      P.tildeCalC i * calE P σ f d₀ d₁ T +
        P.tildeCalC i * (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
          maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hstep := tracking_error_step_le_calE P hcl i hσ ht
  have hbd := tracking_error_boundary_weighted_bound P hcl (prevAgent i) hσ hT
  have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (P.k_pos i).le P.l_pos.le)
  rw [P.tildeCalC_def]; linarith

/-- Tracking error robustness bound in the spatial maximum norm (Equation (13)). -/
theorem theorem_3_2_tracking_error_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ trackingError u uRef i x t) ≤
      P.tildeCalC i * calD P σ f d₀ d₁ t +
        P.tildeCalC i * Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) := by
  have htr := hcl.toIsTrackingErrorSolution
  have hw := normC01_le_of_exp_weighted_le ((htr.regularity i).continuousOn_slice ht.le) σ t _
    (tracking_error_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩)
  have hE_le := calE_le_calD_of_closedLoop P hcl ht.le hσ0.le hσlam
  have hC_pos : 0 ≤ P.tildeCalC i := (P.tildeCalC_pos i).le
  nlinarith

/-! ### Section 3: Section 5.3 — Synchronization error robustness analysis -/

/-- Single-step weighted synchronization error bound (Equations (56) and (57) in Section 5.3). -/
theorem sync_error_weighted_step_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i j : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * syncError u i j x t) ≤
      normC01 (syncErrorInit u₀ i j) +
        normC01 (fun x ↦ observerErrorInit u₀ v₀ qHat₀ i x -
          observerErrorInit u₀ v₀ qHat₀ j x) +
        (2 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * fieldDiff f i j x s) +
        (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₁ i j s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₀ i j s) +
        (|P.k i - P.k j| / P.l) * normC0T T
          (fun s ↦ Real.exp (σ * s) * trackingError u uRef (prevAgent i) 1 s) +
        (P.k j / P.l) * normC0T T
          (fun s ↦ Real.exp (σ * s) * syncError u (prevAgent i) (prevAgent j) 1 s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsy := hcl.toIsSyncErrorSolution
  have htr := hcl.toIsTrackingErrorSolution
  have hobsi := hcl.toIsObserverErrorSolution i
  have hobsj := hcl.toIsObserverErrorSolution j
  have hobs_diff : IsObserverErrorSolution P
      (fun x s ↦ observerErrorField u v qHat i x s - observerErrorField u v qHat j x s)
      (fieldDiff f i j)
      (fun x ↦ observerErrorInit u₀ v₀ qHat₀ i x - observerErrorInit u₀ v₀ qHat₀ j x) :=
    { regularity := hobsi.regularity.sub hobsj.regularity
      pde := fun x hx s hs ↦ by
        rw [partialT_sub hobsi.regularity hobsj.regularity (Ioo_subset_Icc_self hx) hs.le,
          partialXX_sub hobsi.regularity hobsj.regularity (Ioo_subset_Icc_self hx) hs.le,
          hobsi.pde x hx s hs, hobsj.pde x hx s hs, fieldDiff_def]; ring
      bc_left := fun s hs ↦ by
        rw [partialX_sub (hobsi.regularity.differentiable_x s hs.le)
            (hobsj.regularity.differentiable_x s hs.le) ⟨le_rfl, zero_le_one⟩,
          hobsi.bc_left s hs, hobsj.bc_left s hs, sub_zero]
      bc_right := fun s hs ↦ by
        rw [partialX_sub (hobsi.regularity.differentiable_x s hs.le)
            (hobsj.regularity.differentiable_x s hs.le) ⟨zero_le_one, le_rfl⟩,
          hobsi.bc_right s hs, hobsj.bc_right s hs]; ring
      ic := fun x hx ↦ by rw [hobsi.ic x hx, hobsj.ic x hx] }
  have hfij : ContinuousOn (Function.uncurry (fieldDiff f i j)) qBarInfty := by
    rw [show Function.uncurry (fieldDiff f i j) =
        Function.uncurry (f i) - Function.uncurry (f j) from
      funext fun ⟨_, _⟩ ↦ fieldDiff_def f i j _ _]
    exact (hcl.agent_sol i).continuousOn_f.sub (hcl.agent_sol j).continuousOn_f
  let b₀ : ℝ → ℝ := fun s ↦
    (observerErrorField u v qHat i 0 s - observerErrorField u v qHat j 0 s) +
      signalDiff d₀ i j s
  let b₁ : ℝ → ℝ := fun s ↦
    P.k j * syncError u (prevAgent i) (prevAgent j) 1 s +
      ((P.k i - P.k j) * trackingError u uRef (prevAgent i) 1 s + signalDiff d₁ i j s)
  have hq0_time := continuousOn_slice_x hobs_diff.regularity ⟨le_rfl, zero_le_one⟩
  have hu1_time := continuousOn_slice_x (htr.regularity (prevAgent i)) ⟨zero_le_one, le_rfl⟩
  have hsy1_time :=
    continuousOn_slice_x (hsy.regularity (prevAgent i) (prevAgent j)) ⟨zero_le_one, le_rfl⟩
  have hd₀_diff : ContinuousOn (signalDiff d₀ i j) (Ici 0) := by
    rw [show signalDiff d₀ i j = d₀ i - d₀ j from funext (signalDiff_def d₀ i j)]
    exact (hcl.continuousOn_d₀ i).sub (hcl.continuousOn_d₀ j)
  have hd₁_diff : ContinuousOn (signalDiff d₁ i j) (Ici 0) := by
    rw [show signalDiff d₁ i j = d₁ i - d₁ j from funext (signalDiff_def d₁ i j)]
    exact (hcl.continuousOn_d₁ i).sub (hcl.continuousOn_d₁ j)
  have hdiff1 : ContinuousOn (fun s ↦
      (P.k i - P.k j) * trackingError u uRef (prevAgent i) 1 s + signalDiff d₁ i j s) (Ici 0) :=
    (continuousOn_const.mul hu1_time).add hd₁_diff
  have hbc0 : ∀ s : ℝ, 0 < s → syncError u i j 0 s = b₀ s := fun s hs ↦ by
    rw [hsy.bc_left i j s hs]
    dsimp [b₀]; rw [signalDiff_def]
    linarith [hcl.q_sub_qHat_zero_eq_observerErrorField_zero i hs,
      hcl.q_sub_qHat_zero_eq_observerErrorField_zero j hs]
  have hbc1 : ∀ s : ℝ, 0 < s →
      partialX (syncError u i j) 1 s = -P.l * syncError u i j 1 s + b₁ s := fun s hs ↦ by
    rw [hsy.bc_right i j s hs]; dsimp [b₁]
    rw [syncError_eq_trackingError_sub u uRef (prevAgent i) (prevAgent j) 1 s]; ring
  have hmain := mixed_dirichlet_robin_weighted_bound P (hsy.regularity i j) hfij
    (hq0_time.add hd₀_diff) ((continuousOn_const.mul hsy1_time).add hdiff1)
    (hsy.pde i j) hbc0 hbc1 (hsy.ic i j) hσ ht
  have hb₀_add := normC0T_exp_add_le hT σ hq0_time hd₀_diff
  have hq0_bd := normC0T_exp_observerError_zero_le P hobs_diff hfij hσ hT
  have hb₁_1 := normC0T_exp_linear_le hT σ (P.k j) hsy1_time hdiff1
  rw [abs_of_pos (P.k_pos j)] at hb₁_1
  have hb₁_2 := normC0T_exp_linear_le hT σ (P.k i - P.k j) hu1_time hd₁_diff
  have hb₁_mul := mul_le_mul_of_nonneg_left (hb₁_1.trans (add_le_add le_rfl hb₁_2))
    (div_nonneg zero_le_one P.l_pos.le)
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, show (1 / P.l) * P.k j = P.k j / P.l by ring,
    show (1 / P.l) * |P.k i - P.k j| = |P.k i - P.k j| / P.l by ring] at hb₁_mul
  dsimp [b₀, b₁] at hmain
  have h2div : ∀ A : ℝ, (1 / (P.lam - σ)) * A + (1 / (P.lam - σ)) * A = (2 / (P.lam - σ)) * A :=
    fun A ↦ by ring
  linarith [h2div (normCQt T (fun x s ↦ Real.exp (σ * s) * fieldDiff f i j x s))]

private lemma sync_error_step_le_tildeCalE {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i' j' : Fin N) {σ s T : ℝ} (hσ : σ < P.lam) (hs : s ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * s) * syncError u i' j' x s) ≤
      (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
        maxAgentPair (fun r s ↦ normC01 (fun x ↦
          observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
      tildeCalE P σ f d₀ d₁ T +
      (|P.k i' - P.k j'| / P.l) *
        maxAgent (fun r ↦ normC0T T
          (fun t ↦ Real.exp (σ * t) * trackingError u uRef r 1 t)) +
      (P.k j' / P.l) *
        normC0T T (fun t ↦ Real.exp (σ * t) * syncError u (prevAgent i') (prevAgent j') 1 t) := by
  have hstep := sync_error_weighted_step_bound P hcl i' j' hσ hs
  have hlamσ : 0 ≤ P.lam - σ := (sub_pos.mpr hσ).le
  have h1 := le_maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) i' j'
  have h2 := le_maxAgentPair (fun r s ↦ normC01 (fun x ↦
    observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x)) i' j'
  have h3 := mul_le_mul_of_nonneg_left
    (le_maxAgentPair (fun r s ↦ normCQt T (fun x t ↦ Real.exp (σ * t) * fieldDiff f r s x t))
      i' j') (div_nonneg zero_le_two hlamσ)
  have h4 := mul_le_mul_of_nonneg_left
    (le_maxAgentPair (fun r s ↦ normC0T T (fun t ↦ Real.exp (σ * t) * signalDiff d₁ r s t))
      i' j') (div_nonneg zero_le_one P.l_pos.le)
  have h5 := le_maxAgentPair
    (fun r s ↦ normC0T T (fun t ↦ Real.exp (σ * t) * signalDiff d₀ r s t)) i' j'
  have h6 := mul_le_mul_of_nonneg_left
    (le_maxAgent (fun r ↦ normC0T T
      (fun t ↦ Real.exp (σ * t) * trackingError u uRef r 1 t)) (prevAgent i'))
    (div_nonneg (abs_nonneg (P.k i' - P.k j')) P.l_pos.le)
  rw [tildeCalE_def]; linarith

/-- Right-boundary weighted synchronization error bound (Equation (59) in Section 5.3). -/
theorem sync_error_boundary_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i j : Fin N) {σ T : ℝ} (hσ : σ < P.lam) (hT : 0 ≤ T) :
    normC0T T (fun s ↦ Real.exp (σ * s) * syncError u i j 1 s) ≤
      P.calC j * (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
        maxAgentPair (fun r s ↦ normC01 (fun x ↦
          observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
      P.calC j * tildeCalE P σ f d₀ d₁ T +
      (P.calH i j / (1 - P.calN)) *
        maxAgent (fun r ↦ normC0T T
          (fun s ↦ Real.exp (σ * s) * trackingError u uRef r 1 s)) := by
  let A₀ : ℝ := maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
    maxAgentPair (fun r s ↦ normC01 (fun x ↦
      observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))
  let E : ℝ := tildeCalE P σ f d₀ d₁ T
  let Umax : ℝ := maxAgent (fun r ↦ normC0T T
    (fun s ↦ Real.exp (σ * s) * trackingError u uRef r 1 s))
  let X : ℕ → ℝ := fun m ↦ normC0T T
    (fun s ↦ Real.exp (σ * s) * syncError u (shiftAgent i m) (shiftAgent j m) 1 s)
  let B : ℕ → ℝ := fun m ↦ A₀ + E +
    (|P.k (shiftAgent i m) - P.k (shiftAgent j m)| / P.l) * Umax
  have hA₀_nn : 0 ≤ A₀ := add_nonneg (maxAgentPair_nonneg fun _ _ ↦ normC01_nonneg _)
    (maxAgentPair_nonneg fun _ _ ↦ normC01_nonneg _)
  have hE_nn : 0 ≤ E := tildeCalE_nonneg P hσ f d₀ d₁ T
  have hUmax_nn : 0 ≤ Umax := maxAgent_nonneg fun _ ↦ normC0T_nonneg _ _
  have hsy := hcl.toIsSyncErrorSolution
  have hstep : ∀ m : ℕ, X m ≤ B m + (P.k (shiftAgent j m) / P.l) * X (m + 1) := fun m ↦ by
    dsimp [X, B]; rw [shiftAgent_succ i m, shiftAgent_succ j m]
    exact normC0T_exp_eval_le hT σ (hsy.regularity _ _) ⟨zero_le_one, le_rfl⟩ fun _ hs ↦
      sync_error_step_le_tildeCalE P hcl (shiftAgent i m) (shiftAgent j m) hσ hs
  have hrec := cyclic_recursion_steps P j X B hstep N
  have hsum_eq : (∑ m ∈ Finset.range N,
      ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) / P.l ^ m) * B m) =
      P.calMCyclic j * (A₀ + E) + P.calHCyclic i j * Umax := by
    dsimp [B]; rw [MASParams.calMCyclic_def, MASParams.calHCyclic_def]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; rw [pow_succ]; ring
  rw [show X N = X 0 by dsimp [X]; rw [shiftAgent_self, shiftAgent_self, shiftAgent_zero,
      shiftAgent_zero],
    show X 0 = normC0T T (fun s ↦ Real.exp (σ * s) * syncError u i j 1 s) by
      dsimp [X]; rw [shiftAgent_zero, shiftAgent_zero],
    P.prod_shiftAgent_k j, ← P.calN_eq_div_pow, hsum_eq] at hrec
  have hM_le := mul_le_mul_of_nonneg_right (P.calMCyclic_le_calM j) (add_nonneg hA₀_nn hE_nn)
  have hH_le := mul_le_mul_of_nonneg_right (P.calHCyclic_le_calH i j) hUmax_nn
  have h1 : (1 - P.calN) * normC0T T (fun s ↦ Real.exp (σ * s) * syncError u i j 1 s) ≤
      P.calM j * (A₀ + E) + P.calH i j * Umax := by linarith
  rw [← le_div_iff₀' P.one_sub_calN_pos] at h1
  rw [P.calC_def]
  linarith [show (P.calM j * (A₀ + E) + P.calH i j * Umax) / (1 - P.calN) =
    (P.calM j / (1 - P.calN)) * A₀ + (P.calM j / (1 - P.calN)) * E +
      (P.calH i j / (1 - P.calN)) * Umax by ring]

/-- Exponentially weighted synchronization error bound (Section 5.3, line 1500). -/
theorem sync_error_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i j : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * syncError u i j x t) ≤
      P.tildeCalC j * (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
        maxAgentPair (fun r s ↦ normC01 (fun x ↦
          observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
      P.tildeCalC j * tildeCalE P σ f d₀ d₁ T +
      P.tildeCalH i j *
        maxAgent (fun r ↦ normC0T T
          (fun s ↦ Real.exp (σ * s) * trackingError u uRef r 1 s)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hstep := sync_error_step_le_tildeCalE P hcl i j hσ ht
  have hbd := sync_error_boundary_weighted_bound P hcl (prevAgent i) (prevAgent j) hσ hT
  have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (P.k_pos j).le P.l_pos.le)
  have hH_id : (P.k j / P.l) * (P.calH (prevAgent i) (prevAgent j) / (1 - P.calN)) =
      (P.k j * P.calH (prevAgent i) (prevAgent j)) / (P.l * (1 - P.calN)) :=
    div_mul_div_comm _ _ _ _
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hH_id] at hmul
  rw [P.tildeCalC_def, P.tildeCalH_def, add_mul, one_mul, add_mul, one_mul, add_mul]
  linarith

/-- Repaired synchronization error robustness bound for arbitrary heterogeneous gains
$k_r \in (0, l)$. -/
theorem theorem_3_3_sync_error_bound_repaired {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i j : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ syncError u i j x t) ≤
      P.tildeCalC j * tildeCalD P σ f d₀ d₁ t +
        P.tildeCalC j * Real.exp (-σ * t) *
          (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
            maxAgentPair (fun r s ↦ normC01 (fun x ↦
              observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
        P.tildeCalH i j * maxAgent P.tildeCalC *
          (calD P σ f d₀ d₁ t +
            Real.exp (-σ * t) *
              (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
                maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) := by
  have hsy := hcl.toIsSyncErrorSolution
  have htr := hcl.toIsTrackingErrorSolution
  have hw := sync_error_weighted_bound P hcl i j hσlam ⟨ht.le, le_rfl⟩
  have hE_nn : 0 ≤ calE P σ f d₀ d₁ t +
      (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
        maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) :=
    add_nonneg (calE_nonneg P hσlam f d₀ d₁ t)
      (add_nonneg (maxAgent_nonneg fun _ ↦ normC01_nonneg _)
        (maxAgent_nonneg fun _ ↦ normC01_nonneg _))
  have hUmax_le : maxAgent (fun r ↦ normC0T t
      (fun s ↦ Real.exp (σ * s) * trackingError u uRef r 1 s)) ≤
      maxAgent P.tildeCalC *
        (calE P σ f d₀ d₁ t +
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) := by
    apply maxAgent_le; intro r
    apply normC0T_exp_eval_le ht.le σ (htr.regularity r) ⟨zero_le_one, le_rfl⟩; intro s hs
    have htr_w := tracking_error_weighted_bound P hcl r hσlam hs
    have hC_le := le_maxAgent P.tildeCalC r
    nlinarith
  have hH_nn : 0 ≤ P.tildeCalH i j := P.tildeCalH_nonneg i j
  have hw2 := hw.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hUmax_le hH_nn) _)
  have hw3 := normC01_le_of_exp_weighted_le ((hsy.regularity i j).continuousOn_slice ht.le)
    σ t _ hw2
  have hE_le := calE_le_calD_of_closedLoop P hcl ht.le hσ0.le hσlam
  have htildeE_le := tildeCalE_le_tildeCalD_of_closedLoop P hcl ht.le hσ0.le hσlam
  have hCj_nn : 0 ≤ P.tildeCalC j := (P.tildeCalC_pos j).le
  have hCmax_nn : 0 ≤ maxAgent P.tildeCalC := maxAgent_nonneg fun r ↦ (P.tildeCalC_pos r).le
  have hHC_nn : 0 ≤ P.tildeCalH i j * maxAgent P.tildeCalC := mul_nonneg hH_nn hCmax_nn
  nlinarith

/-- Synchronization error robustness bound under uniform control gains $k_r = k_0$
(Equation (15)). -/
theorem theorem_3_3_sync_error_bound_uniform {N : ℕ} [NeZero N] (P : MASParams N)
    {k₀ : ℝ} (hk : ∀ r : Fin N, P.k r = k₀)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i j : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ syncError u i j x t) ≤
      P.tildeCalC j * tildeCalD P σ f d₀ d₁ t +
        P.tildeCalC j * Real.exp (-σ * t) *
          (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
            maxAgentPair (fun r s ↦ normC01 (fun x ↦
              observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
        P.tildeCalH i j * P.tildeCalC i *
          (calD P σ f d₀ d₁ t +
            Real.exp (-σ * t) *
              (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
                maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) := by
  have hrep := theorem_3_3_sync_error_bound_repaired P hcl i j hσ0 hσlam ht
  rw [P.tildeCalH_eq_zero_of_uniform hk i j] at hrep ⊢
  simpa using hrep

/-! ### Section 4: Zero-disturbance exponential tracking and synchronization corollaries -/

private lemma normC0T_eq_zero_of_eq_zero {d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t : ℝ, 0 ≤ t → d t = 0) : normC0T T d = 0 :=
  le_antisymm (normC0T_le hT fun t ht ↦ by rw [hd t ht.1, abs_zero]) (normC0T_nonneg T d)

private lemma normCQt_eq_zero_of_eq_zero {f : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f x t = 0) : normCQt T f = 0 :=
  le_antisymm (normCQt_le hT fun x hx t ht ↦ by rw [hf x hx t ht.1, abs_zero])
    (normCQt_nonneg T f)

private lemma maxAgent_eq_zero {N : ℕ} [NeZero N] {g : Fin N → ℝ} (hg : ∀ i, g i = 0) :
    maxAgent g = 0 :=
  le_antisymm (maxAgent_le fun i ↦ (hg i).le) (maxAgent_nonneg fun i ↦ (hg i).ge)

private lemma maxAgentPair_eq_zero {N : ℕ} [NeZero N] {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j, g i j = 0) : maxAgentPair g = 0 :=
  le_antisymm (maxAgentPair_le fun i j ↦ (hg i j).le)
    (maxAgentPair_nonneg fun i j ↦ (hg i j).ge)

private lemma tendsto_zero_of_nonneg_le_mul_exp_neg {g : ℝ → ℝ} (C : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hg0 : ∀ t : ℝ, 0 ≤ g t) (hgb : ∀ t : ℝ, 0 < t → g t ≤ C * Real.exp (-σ * t)) :
    Tendsto g atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-σ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ))
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-σ * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hg0) ((eventually_gt_atTop (0 : ℝ)).mono hgb)

/-- Under identically vanishing unobservable disturbances $f^{(i)} \equiv d_0^{(i)} \equiv
d_1^{(i)} \equiv 0$, the tracking disturbance aggregate $\mathcal{D}(t)$ vanishes for all
$t \ge 0$. -/
theorem calD_eq_zero_of_zero_disturbance {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    {f : Fin N → ℝ → ℝ → ℝ} {d₀ d₁ : Fin N → ℝ → ℝ}
    (hf0 : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f i x t = 0)
    (hd₀0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₀ i t = 0)
    (hd₁0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₁ i t = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    calD P σ f d₀ d₁ t = 0 := by
  rw [calD_def, maxAgent_eq_zero fun i ↦ normCQt_eq_zero_of_eq_zero ht (hf0 i),
    maxAgent_eq_zero fun i ↦ normC0T_eq_zero_of_eq_zero ht (hd₀0 i),
    maxAgent_eq_zero fun i ↦ normC0T_eq_zero_of_eq_zero ht (hd₁0 i)]
  ring

/-- Under identically vanishing unobservable disturbances $f^{(i)} \equiv d_0^{(i)} \equiv
d_1^{(i)} \equiv 0$, the pairwise synchronization disturbance aggregate
$\widetilde{\mathcal{D}}(t)$ vanishes for all $t \ge 0$. -/
theorem tildeCalD_eq_zero_of_zero_disturbance {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    {f : Fin N → ℝ → ℝ → ℝ} {d₀ d₁ : Fin N → ℝ → ℝ}
    (hf0 : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f i x t = 0)
    (hd₀0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₀ i t = 0)
    (hd₁0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₁ i t = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    tildeCalD P σ f d₀ d₁ t = 0 := by
  rw [tildeCalD_def,
    maxAgentPair_eq_zero fun i j ↦ normCQt_eq_zero_of_eq_zero ht fun x hx s hs ↦ by
      rw [fieldDiff_def, hf0 i x hx s hs, hf0 j x hx s hs, sub_self],
    maxAgentPair_eq_zero fun i j ↦ normC0T_eq_zero_of_eq_zero ht fun s hs ↦ by
      rw [signalDiff_def, hd₀0 i s hs, hd₀0 j s hs, sub_self],
    maxAgentPair_eq_zero fun i j ↦ normC0T_eq_zero_of_eq_zero ht fun s hs ↦ by
      rw [signalDiff_def, hd₁0 i s hs, hd₁0 j s hs, sub_self]]
  ring

/-- In the absence of unobservable disturbances ($f^{(i)} \equiv d_0^{(i)} \equiv d_1^{(i)}
\equiv 0$), each agent's tracking error decays exponentially and converges to zero as
$t \to \infty$. -/
theorem theorem_3_2_exp_decay_of_zero_disturbance {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (hf0 : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f i x t = 0)
    (hd₀0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₀ i t = 0)
    (hd₁0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₁ i t = 0)
    (i : Fin N) :
    (∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ trackingError u uRef i x t) ≤
        P.tildeCalC i * Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) ∧
      Tendsto (fun t ↦ normC01 (fun x ↦ trackingError u uRef i x t)) atTop (𝓝 0) := by
  have hbd : ∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ trackingError u uRef i x t) ≤
        P.tildeCalC i * Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) := fun {σ t} hσ ht ↦ by
    have h := theorem_3_2_tracking_error_bound P hcl i hσ.1 hσ.2 ht
    rwa [calD_eq_zero_of_zero_disturbance P σ hf0 hd₀0 hd₁0 ht.le, mul_zero, zero_add] at h
  refine ⟨hbd, tendsto_zero_of_nonneg_le_mul_exp_neg
    (P.tildeCalC i * (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
      maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))))
    (half_pos P.lam_pos) (fun _ ↦ normC01_nonneg _) fun t ht ↦
      (hbd ⟨half_pos P.lam_pos, half_lt_self P.lam_pos⟩ ht).trans_eq (by ring)⟩

/-- In the absence of unobservable disturbances ($f^{(i)} \equiv d_0^{(i)} \equiv d_1^{(i)}
\equiv 0$), every pairwise synchronization error decays exponentially and converges to zero as
$t \to \infty$. -/
theorem theorem_3_3_exp_decay_of_zero_disturbance {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (hf0 : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f i x t = 0)
    (hd₀0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₀ i t = 0)
    (hd₁0 : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → d₁ i t = 0)
    (i j : Fin N) :
    (∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ syncError u i j x t) ≤
        P.tildeCalC j * Real.exp (-σ * t) *
          (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
            maxAgentPair (fun r s ↦ normC01 (fun x ↦
              observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
        P.tildeCalH i j * maxAgent P.tildeCalC * Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) ∧
      Tendsto (fun t ↦ normC01 (fun x ↦ syncError u i j x t)) atTop (𝓝 0) := by
  have hbd : ∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ syncError u i j x t) ≤
        P.tildeCalC j * Real.exp (-σ * t) *
          (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
            maxAgentPair (fun r s ↦ normC01 (fun x ↦
              observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
        P.tildeCalH i j * maxAgent P.tildeCalC * Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) := fun {σ t} hσ ht ↦ by
    have h := theorem_3_3_sync_error_bound_repaired P hcl i j hσ.1 hσ.2 ht
    rw [tildeCalD_eq_zero_of_zero_disturbance P σ hf0 hd₀0 hd₁0 ht.le,
      calD_eq_zero_of_zero_disturbance P σ hf0 hd₀0 hd₁0 ht.le] at h
    linarith
  refine ⟨hbd, tendsto_zero_of_nonneg_le_mul_exp_neg
    (P.tildeCalC j * (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
      maxAgentPair (fun r s ↦ normC01 (fun x ↦
        observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
      P.tildeCalH i j * maxAgent P.tildeCalC *
        (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
          maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))))
    (half_pos P.lam_pos) (fun _ ↦ normC01_nonneg _) fun t ht ↦
      (hbd ⟨half_pos P.lam_pos, half_lt_self P.lam_pos⟩ ht).trans_eq (by ring)⟩

end Papers.arxiv_2605_19992

end
