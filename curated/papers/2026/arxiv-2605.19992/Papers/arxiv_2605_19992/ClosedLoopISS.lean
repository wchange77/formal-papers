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

public import Papers.arxiv_2605_19992.ObserverStability
public import Papers.arxiv_2605_19992.TrackingSyncStability

/-!
# Closed-Loop Input-to-State Stability Analysis (Section 5.4 and Theorem 3.4)

Formalizes Section 5.4, Theorem 3.4, and the zero-input exponential decay remark of Yongchun Bi,
Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust synchronization for multi-agent systems governed
by PDEs with observable and unobservable disturbances* (`arXiv:2605.19992v1`).

## Main declarations

* `step1_decoupledW_weighted_bound`, `step1_decoupledW_iss_bound`,
  `step1_observer_qHat_weighted_bound`, `step2_auxV_weighted_bound`, `step2_auxV_iss_bound`,
  `step3_ref_weighted_bound`, `step3_ref_iss_bound` (Section 5.4, Eqs. (2), (31), (62)–(68))
* `theorem_3_4_closed_loop_iss` (Theorem 3.4, Eq. (17)),
  `theorem_3_4_exp_decay_of_zero_inputs` (Remark at line 601 of `MAS_arxive_0515.tex`)

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Private continuity, weight-removal, and zero-input helpers -/

private lemma continuousOn_slice_x {w : ℝ → ℝ → ℝ} (hw : IsClassicalParabolicField w)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s ↦ w x s) (Ici 0) :=
  hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx, hs⟩

private lemma continuousOn_ic_of_parabolic {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : IsClassicalParabolicField u) (hic : ∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x) :
    ContinuousOn u₀ (Icc 0 1) :=
  (hu.continuousOn_slice le_rfl).congr fun x hx ↦ (hic x hx).symm

private lemma exp_neg_mul_normC0T_Ici {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Ici 0)) :
    Real.exp (-σ * t) * normC0T t (fun s ↦ Real.exp (σ * s) * d s) ≤ normC0T t d :=
  exp_neg_mul_normC0T_exp_mul_le ht hσ (hd.mono fun _ hs ↦ hs.1)

private lemma exp_neg_mul_normCQt_qBar {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) qBarInfty) :
    Real.exp (-σ * t) * normCQt t (fun x s ↦ Real.exp (σ * s) * f x s) ≤ normCQt t f :=
  exp_neg_mul_normCQt_exp_mul_le ht hσ (hf.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

private lemma calE_le_calD_of_closedLoop {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    {σ t : ℝ} (ht : 0 ≤ t) (hσ0 : 0 ≤ σ) (hσlam : σ < P.lam) :
    Real.exp (-σ * t) * calE P σ f d₀ d₁ t ≤ calD P σ f d₀ d₁ t :=
  exp_neg_mul_calE_le_calD P ht hσ0 hσlam
    (fun s ↦ (hcl.agent_sol s).continuousOn_f.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
    (fun s ↦ (hcl.continuousOn_d₀ s).mono fun _ hs ↦ hs.1)
    (fun s ↦ (hcl.continuousOn_d₁ s).mono fun _ hs ↦ hs.1)

private lemma normC0T_eq_zero_of_eq_zero {d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t : ℝ, 0 ≤ t → d t = 0) : normC0T T d = 0 :=
  le_antisymm (normC0T_le hT fun t ht ↦ by rw [hd t ht.1, abs_zero]) (normC0T_nonneg T d)

/-! ### Section 2: Subsystem weighted and ISS bounds (Steps 1–3 of Section 5.4) -/

/-- Weighted bound for the decoupled state $w^{(i)} = u^{(i)} - v^{(i)}$ (Section 5.4,
Step 1, Equation (62)). -/
theorem step1_decoupledW_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * decoupledW u v i x t) ≤
      normC01 (decoupledWInit u₀ v₀ i) +
        (1 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * q i s) := by
  have hw := hcl.toIsDecoupledWSystemSolution i
  simpa only [mul_zero, normC0T_zero (ht.1.trans ht.2), add_zero] using
    mixed_dirichlet_robin_weighted_bound P (u := decoupledW u v i) (f := f i) (b₀ := q i)
      (b₁ := fun _ ↦ 0) (u₀ := decoupledWInit u₀ v₀ i) hw.regularity
      (hcl.agent_sol i).continuousOn_f (hcl.continuousOn_q i) continuousOn_const hw.pde hw.bc_left
      (fun s hs ↦ by rw [hw.bc_right s hs]; ring) hw.ic hσ ht

/-- Input-to-state stability bound for the decoupled $w^{(i)}$-system for $t > 0$
(Equation (31) and Remark 5.2). -/
theorem step1_decoupledW_iss_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ decoupledW u v i x t) ≤
      Real.exp (-σ * t) * normC01 (decoupledWInit u₀ v₀ i) +
        (1 / (P.lam - σ)) * normCQt t (f i) + normC0T t (q i) := by
  have hbound := normC01_le_of_exp_weighted_le
    ((hcl.toIsDecoupledWSystemSolution i).regularity.continuousOn_slice ht.le) σ t _
    (step1_decoupledW_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩)
  nlinarith [exp_neg_mul_normCQt_qBar ht.le hσ0.le (hcl.agent_sol i).continuousOn_f,
    exp_neg_mul_normC0T_Ici ht.le hσ0.le (hcl.continuousOn_q i),
    div_nonneg zero_le_one (sub_pos.mpr hσlam).le]

/-- Weighted bound for the disturbance observer state $\hat{q}^{(i)}$ (Section 5.4,
Step 1, Equations (64)–(65)). -/
theorem step1_observer_qHat_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * qHat i x t) ≤
      normC01 (decoupledWInit u₀ v₀ i) +
        normC01 (observerErrorInit u₀ v₀ qHat₀ i) +
        normC0T T (fun s ↦ Real.exp (σ * s) * q i s) +
        (2 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s) := by
  have hw := hcl.toIsDecoupledWSystemSolution i
  have hobs := hcl.toIsObserverErrorSolution i
  have hfi := (hcl.agent_sol i).continuousOn_f
  rw [show (fun x ↦ Real.exp (σ * t) * qHat i x t) = fun x ↦
      (Real.exp (σ * t) * decoupledW u v i x t) -
        (Real.exp (σ * t) * observerErrorField u v qHat i x t) by
    ext x; rw [qHat_eq_decoupledW_sub_observerErrorField u v qHat i x t]; ring]
  have hw_c : ContinuousOn (fun x ↦ Real.exp (σ * t) * decoupledW u v i x t) (Icc 0 1) :=
    continuousOn_const.mul (hw.regularity.continuousOn_slice ht.1)
  have hq_c : ContinuousOn (fun x ↦ Real.exp (σ * t) * observerErrorField u v qHat i x t)
      (Icc 0 1) := continuousOn_const.mul (hobs.regularity.continuousOn_slice ht.1)
  have htri := normC01_sub_le hw_c hq_c
  have hmono := normCQt_mono ht.1 ht.2
    (show ContinuousOn (Function.uncurry (fun x s ↦ Real.exp (σ * s) * f i x s)) (qBarTau T) from
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
        (hfi.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩))
  rw [show (2 / (P.lam - σ)) = 1 / (P.lam - σ) + 1 / (P.lam - σ) by ring, add_mul]
  linarith [step1_decoupledW_weighted_bound P hcl i hσ ht,
    observer_error_weighted_max_bound P hobs hfi hσ ht.1,
    mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_one (sub_pos.mpr hσ).le)]

/-- Weighted bound for the auxiliary state $v^{(i)}$ (Section 5.4, Step 2, Equation (67)). -/
theorem step2_auxV_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * v i x t) ≤
      normC01 (v₀ i) + normC01 (decoupledWInit u₀ v₀ i) +
        (P.k i * P.calC (prevAgent i) / P.l) *
          maxAgent (fun s ↦ normC01 (trackingErrorInit u₀ uRef₀ s)) +
        (1 + P.k i * P.calC (prevAgent i) / P.l) *
          maxAgent (fun s ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ s)) +
        normC0T T (fun s ↦ Real.exp (σ * s) * r s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * q i s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * d₀ i s) +
        (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * d₁ i s) +
        (2 / (P.lam - σ)) * normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s) +
        (P.k i * P.calC (prevAgent i) / P.l) * calE P σ f d₀ d₁ T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hv := hcl.aux_sol i
  have hqHat0_time := continuousOn_slice_x (hcl.obs_sol i).regularity ⟨le_rfl, zero_le_one⟩
  have hu1_time := continuousOn_slice_x
    (hcl.toIsTrackingErrorSolution.regularity (prevAgent i)) ⟨zero_le_one, le_rfl⟩
  let b₀ : ℝ → ℝ := fun s ↦ (-1 * qHat i 0 s + r s) + d₀ i s
  let b₁ : ℝ → ℝ := fun s ↦ P.k i * trackingError u uRef (prevAgent i) 1 s + d₁ i s
  have hq_r_cont : ContinuousOn (fun s ↦ -1 * qHat i 0 s + r s) (Ici 0) :=
    (continuousOn_const.mul hqHat0_time).add hcl.ref_sol.continuousOn_r
  have hmain := mixed_dirichlet_robin_weighted_bound P
    (u := v i) (f := fun _ _ ↦ 0) (b₀ := b₀) (b₁ := b₁) (u₀ := v₀ i) hv.regularity
    continuousOn_const (hq_r_cont.add (hcl.continuousOn_d₀ i))
    ((continuousOn_const.mul hu1_time).add (hcl.continuousOn_d₁ i))
    (fun x hx s hs ↦ by rw [hv.pde x hx s hs]; ring)
    (fun s hs ↦ by rw [hv.bc_left s hs, controlU0_def]; dsimp only [b₀]; ring)
    (fun s hs ↦ by rw [hv.bc_right s hs, controlU1_def, ← trackingError_def]) hv.ic hσ ht
  simp only [mul_zero, normCQt_zero hT, add_zero] at hmain
  dsimp only [b₀, b₁] at hmain
  have hb₀_1 := normC0T_exp_add_le hT σ hq_r_cont (hcl.continuousOn_d₀ i)
  have hb₀_2 := normC0T_exp_linear_le hT σ (-1) hqHat0_time hcl.ref_sol.continuousOn_r
  rw [abs_neg, abs_one, one_mul] at hb₀_2
  have hqHat0_bd := normC0T_exp_eval_le hT σ (hcl.obs_sol i).regularity ⟨le_rfl, zero_le_one⟩
    fun s hs ↦ step1_observer_qHat_weighted_bound P hcl i hσ hs
  have hb₁_lin := mul_le_mul_of_nonneg_left
    (normC0T_exp_linear_le hT σ (P.k i) hu1_time (hcl.continuousOn_d₁ i))
    (div_nonneg zero_le_one P.l_pos.le)
  rw [abs_of_pos (P.k_pos i), mul_add, ← mul_assoc] at hb₁_lin
  have htr_mul := mul_le_mul_of_nonneg_left
    (tracking_error_boundary_weighted_bound P hcl (prevAgent i) hσ hT)
    (mul_nonneg (div_nonneg zero_le_one P.l_pos.le) (P.k_pos i).le)
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show (1 / P.l * P.k i) * P.calC (prevAgent i) =
      P.k i * P.calC (prevAgent i) / P.l by ring] at htr_mul
  linarith [le_maxAgent (fun s ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ s)) i]

/-- Input-to-state stability bound for the auxiliary state $v^{(i)}$ for $t > 0$. -/
theorem step2_auxV_iss_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ v i x t) ≤
      Real.exp (-σ * t) * (normC01 (v₀ i) + normC01 (decoupledWInit u₀ v₀ i) +
        (P.k i * P.calC (prevAgent i) / P.l) *
          maxAgent (fun s ↦ normC01 (trackingErrorInit u₀ uRef₀ s)) +
        (1 + P.k i * P.calC (prevAgent i) / P.l) *
          maxAgent (fun s ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ s))) +
        normC0T t r + normC0T t (q i) + normC0T t (d₀ i) +
        (1 / P.l) * normC0T t (d₁ i) + (2 / (P.lam - σ)) * normCQt t (f i) +
        (P.k i * P.calC (prevAgent i) / P.l) * calD P σ f d₀ d₁ t := by
  have hw := normC01_le_of_exp_weighted_le
    ((hcl.aux_sol i).regularity.continuousOn_slice ht.le) σ t _
    (step2_auxV_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩)
  nlinarith [exp_neg_mul_normC0T_Ici ht.le hσ0.le hcl.ref_sol.continuousOn_r,
    exp_neg_mul_normC0T_Ici ht.le hσ0.le (hcl.continuousOn_q i),
    exp_neg_mul_normC0T_Ici ht.le hσ0.le (hcl.continuousOn_d₀ i),
    exp_neg_mul_normC0T_Ici ht.le hσ0.le (hcl.continuousOn_d₁ i),
    exp_neg_mul_normCQt_qBar ht.le hσ0.le (hcl.agent_sol i).continuousOn_f,
    calE_le_calD_of_closedLoop P hcl ht.le hσ0.le hσlam,
    div_nonneg zero_le_one P.l_pos.le, div_nonneg zero_le_two (sub_pos.mpr hσlam).le,
    div_nonneg (mul_nonneg (P.k_pos i).le (P.calC_pos (prevAgent i)).le) P.l_pos.le]

/-- Weighted bound for the reference state $u^{\mathrm{ref}}$ (Section 5.4, Step 3,
Equation (68)). -/
theorem step3_ref_weighted_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * uRef x t) ≤
      normC01 uRef₀ + normC0T T (fun s ↦ Real.exp (σ * s) * r s) := by
  have hr := hcl.ref_sol
  simpa only [mul_zero, normCQt_zero (ht.1.trans ht.2), normC0T_zero (ht.1.trans ht.2),
    add_zero] using mixed_dirichlet_robin_weighted_bound P (u := uRef) (f := fun _ _ ↦ 0)
    (b₀ := r) (b₁ := fun _ ↦ 0) (u₀ := uRef₀) hr.regularity continuousOn_const
    hr.continuousOn_r continuousOn_const (fun x hx s hs ↦ by rw [hr.pde x hx s hs]; ring)
    hr.bc_left (fun s hs ↦ by rw [hr.bc_right s hs]; ring) hr.ic hσ ht

/-- Input-to-state stability bound for the reference system $u^{\mathrm{ref}}$ for $t > 0$
(Equation (2) and Remark 5.2). -/
theorem step3_ref_iss_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ uRef x t) ≤
      Real.exp (-σ * t) * normC01 uRef₀ + normC0T t r := by
  have hw := normC01_le_of_exp_weighted_le (hcl.ref_sol.regularity.continuousOn_slice ht.le)
    σ t _ (step3_ref_weighted_bound P hcl hσlam ⟨ht.le, le_rfl⟩)
  linarith [exp_neg_mul_normC0T_Ici ht.le hσ0.le hcl.ref_sol.continuousOn_r]

/-! ### Section 3: Closed-loop ISS theorem and zero-input exponential decay -/

/-- Closed-loop input-to-state stability in the spatial max-norm for all $t > 0$
(Equation (17)). -/
theorem theorem_3_4_closed_loop_iss {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
        normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t) ≤
      (1 + 2 * P.tildeCalC i) * Real.exp (-σ * t) *
          (2 * maxAgent (fun s ↦ normC01 (u₀ s)) + normC01 uRef₀) +
        (4 + 2 * P.tildeCalC i) * Real.exp (-σ * t) *
          (maxAgent (fun s ↦ normC01 (v₀ s)) + maxAgent (fun s ↦ normC01 (qHat₀ s))) +
        3 * normC0T t r + 2 * normC0T t (q i) +
        (1 + 2 * P.tildeCalC i) * calD P σ f d₀ d₁ t := by
  have href_slice := hcl.ref_sol.regularity.continuousOn_slice ht.le
  have hv_slice := (hcl.aux_sol i).regularity.continuousOn_slice ht.le
  have hqHat_slice := (hcl.obs_sol i).regularity.continuousOn_slice ht.le
  have htr_slice := (hcl.toIsTrackingErrorSolution.regularity i).continuousOn_slice ht.le
  have hu_tri : normC01 (fun x ↦ u i x t) ≤
      normC01 (fun x ↦ trackingError u uRef i x t) + normC01 (fun x ↦ uRef x t) := by
    rw [show (fun x ↦ u i x t) = fun x ↦ trackingError u uRef i x t + uRef x t by
      ext x; rw [trackingError_def]; ring]
    exact normC01_add_le htr_slice href_slice
  have hu_w : Real.exp (σ * t) * normC01 (fun x ↦ u i x t) ≤
      Real.exp (σ * t) * normC01 (fun x ↦ trackingError u uRef i x t) +
        Real.exp (σ * t) * normC01 (fun x ↦ uRef x t) := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hu_tri (Real.exp_pos (σ * t)).le
  have h_tr_w := tracking_error_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩
  have h_ref_w := step3_ref_weighted_bound P hcl hσlam ⟨ht.le, le_rfl⟩
  have h_v_w := step2_auxV_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩
  have h_qHat_w := step1_observer_qHat_weighted_bound P hcl i hσlam ⟨ht.le, le_rfl⟩
  rw [normC01_const_mul htr_slice (Real.exp_pos _).le] at h_tr_w
  rw [normC01_const_mul href_slice (Real.exp_pos _).le] at h_ref_w
  rw [normC01_const_mul hv_slice (Real.exp_pos _).le] at h_v_w
  rw [normC01_const_mul hqHat_slice (Real.exp_pos _).le] at h_qHat_w
  have hu0_c : ∀ s, ContinuousOn (u₀ s) (Icc 0 1) := fun s ↦
    continuousOn_ic_of_parabolic (hcl.agent_sol s).regularity (hcl.agent_sol s).ic
  have hv0_c : ∀ s, ContinuousOn (v₀ s) (Icc 0 1) := fun s ↦
    continuousOn_ic_of_parabolic (hcl.aux_sol s).regularity (hcl.aux_sol s).ic
  have hqHat0_c : ∀ s, ContinuousOn (qHat₀ s) (Icc 0 1) := fun s ↦
    continuousOn_ic_of_parabolic (hcl.obs_sol s).regularity (hcl.obs_sol s).ic
  have href0_c : ContinuousOn uRef₀ (Icc 0 1) :=
    continuousOn_ic_of_parabolic hcl.ref_sol.regularity hcl.ref_sol.ic
  set U0 := maxAgent (fun s ↦ normC01 (u₀ s))
  set V0 := maxAgent (fun s ↦ normC01 (v₀ s))
  set QH0 := maxAgent (fun s ↦ normC01 (qHat₀ s))
  set Ut0 := maxAgent (fun s ↦ normC01 (trackingErrorInit u₀ uRef₀ s))
  set Qt0 := maxAgent (fun s ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ s))
  have h_ut_init : Ut0 ≤ U0 + normC01 uRef₀ := maxAgent_le fun s ↦ by
    rw [show trackingErrorInit u₀ uRef₀ s = fun x ↦ u₀ s x - uRef₀ x from
      funext fun _ ↦ trackingErrorInit_def _ _ _ _]
    linarith [normC01_sub_le (hu0_c s) href0_c, le_maxAgent (fun k ↦ normC01 (u₀ k)) s]
  have h_w_init : normC01 (decoupledWInit u₀ v₀ i) ≤ U0 + V0 := by
    rw [show decoupledWInit u₀ v₀ i = fun x ↦ u₀ i x - v₀ i x from
      funext fun _ ↦ decoupledWInit_def _ _ _ _]
    linarith [normC01_sub_le (hu0_c i) (hv0_c i),
      le_maxAgent (fun s ↦ normC01 (u₀ s)) i, le_maxAgent (fun s ↦ normC01 (v₀ s)) i]
  have h_q_init : Qt0 ≤ U0 + V0 + QH0 := maxAgent_le fun s ↦ by
    have hsub_c : ContinuousOn (fun x ↦ u₀ s x - v₀ s x) (Icc 0 1) := (hu0_c s).sub (hv0_c s)
    rw [show observerErrorInit u₀ v₀ qHat₀ s = fun x ↦ (u₀ s x - v₀ s x) - qHat₀ s x from
      funext fun _ ↦ observerErrorInit_def _ _ _ _ _]
    linarith [normC01_sub_le hsub_c (hqHat0_c s), normC01_sub_le (hu0_c s) (hv0_c s),
      le_maxAgent (fun k ↦ normC01 (u₀ k)) s, le_maxAgent (fun k ↦ normC01 (v₀ k)) s,
      le_maxAgent (fun k ↦ normC01 (qHat₀ k)) s]
  have h_f_d_le_E : 2 * ((2 / (P.lam - σ)) * normCQt t (fun x s ↦ Real.exp (σ * s) * f i x s)) +
      normC0T t (fun s ↦ Real.exp (σ * s) * d₀ i s) +
      (1 / P.l) * normC0T t (fun s ↦ Real.exp (σ * s) * d₁ i s) ≤ 2 * calE P σ f d₀ d₁ t := by
    rw [calE_def]
    linarith [mul_le_mul_of_nonneg_left
        (le_maxAgent (fun s ↦ normCQt t (fun x τ ↦ Real.exp (σ * τ) * f s x τ)) i)
        (div_nonneg zero_le_two (sub_pos.mpr hσlam).le),
      mul_le_mul_of_nonneg_left
        (le_maxAgent (fun s ↦ normC0T t (fun τ ↦ Real.exp (σ * τ) * d₁ s τ)) i)
        (div_nonneg zero_le_one P.l_pos.le),
      le_maxAgent (fun s ↦ normC0T t (fun τ ↦ Real.exp (σ * τ) * d₀ s τ)) i,
      mul_nonneg (div_nonneg zero_le_one P.l_pos.le)
        (maxAgent_nonneg fun s ↦ normC0T_nonneg t (fun τ ↦ Real.exp (σ * τ) * d₁ s τ)),
      maxAgent_nonneg fun s ↦ normC0T_nonneg t (fun τ ↦ Real.exp (σ * τ) * d₀ s τ)]
  have h_weighted_sum :
      Real.exp (σ * t) * (normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
        normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t)) ≤
      (1 + 2 * P.tildeCalC i) * (2 * U0 + normC01 uRef₀) +
        (4 + 2 * P.tildeCalC i) * (V0 + QH0) +
        (1 + 2 * P.tildeCalC i) * calE P σ f d₀ d₁ t +
        3 * normC0T t (fun s ↦ Real.exp (σ * s) * r s) +
        2 * normC0T t (fun s ↦ Real.exp (σ * s) * q i s) := by
    rw [mul_add] at h_tr_w
    rw [show P.k i * P.calC (prevAgent i) / P.l = P.tildeCalC i - 1 by rw [P.tildeCalC_def]; ring,
      show (1 + (P.tildeCalC i - 1)) * Qt0 = P.tildeCalC i * Qt0 by ring] at h_v_w
    have h_rhs : (1 + 2 * P.tildeCalC i) * (2 * U0 + normC01 uRef₀) +
        (4 + 2 * P.tildeCalC i) * (V0 + QH0) + (1 + 2 * P.tildeCalC i) * calE P σ f d₀ d₁ t =
        2 * normC01 uRef₀ + P.tildeCalC i * (U0 + normC01 uRef₀) +
          (P.tildeCalC i - 1) * (U0 + normC01 uRef₀) + 2 * (U0 + V0) +
          2 * (P.tildeCalC i * (U0 + V0 + QH0)) + (U0 + V0 + QH0) + V0 + 3 * QH0 +
          P.tildeCalC i * calE P σ f d₀ d₁ t +
          (P.tildeCalC i - 1) * calE P σ f d₀ d₁ t + 2 * calE P σ f d₀ d₁ t := by ring
    rw [mul_add, mul_add, mul_add]
    linarith [mul_le_mul_of_nonneg_left h_ut_init (P.tildeCalC_pos i).le,
      mul_le_mul_of_nonneg_left h_ut_init (sub_nonneg.mpr (P.one_lt_tildeCalC i).le),
      mul_le_mul_of_nonneg_left h_q_init (P.tildeCalC_pos i).le,
      le_maxAgent (fun s ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ s)) i,
      le_maxAgent (fun s ↦ normC01 (v₀ s)) i,
      maxAgent_nonneg fun s ↦ normC01_nonneg (qHat₀ s)]
  have hmul := mul_le_mul_of_nonneg_left h_weighted_sum (Real.exp_pos (-σ * t)).le
  rw [exp_neg_sigma_mul_cancel] at hmul
  nlinarith [(P.tildeCalC_pos i).le, calE_le_calD_of_closedLoop P hcl ht.le hσ0.le hσlam,
    exp_neg_mul_normC0T_Ici ht.le hσ0.le hcl.ref_sol.continuousOn_r,
    exp_neg_mul_normC0T_Ici ht.le hσ0.le (hcl.continuousOn_q i)]

/-- In the absence of the reference input ($r \equiv 0$), observable disturbance
($q^{(i)} \equiv 0$), and unobservable disturbances ($f \equiv d_0 \equiv d_1 \equiv 0$), all
four closed-loop state norms satisfy pure exponential decay for any $\sigma \in (0, \lambda)$ and
converge to zero as $t \to \infty$. -/
theorem theorem_3_4_exp_decay_of_zero_inputs {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) (i : Fin N)
    (hr0 : ∀ t : ℝ, 0 ≤ t → r t = 0) (hq0 : ∀ t : ℝ, 0 ≤ t → q i t = 0)
    (hf0 : ∀ j : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → f j x t = 0)
    (hd₀0 : ∀ j : Fin N, ∀ t : ℝ, 0 ≤ t → d₀ j t = 0)
    (hd₁0 : ∀ j : Fin N, ∀ t : ℝ, 0 ≤ t → d₁ j t = 0) :
    (∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
          normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t) ≤
        ((1 + 2 * P.tildeCalC i) * (2 * maxAgent (fun s ↦ normC01 (u₀ s)) + normC01 uRef₀) +
          (4 + 2 * P.tildeCalC i) *
            (maxAgent (fun s ↦ normC01 (v₀ s)) + maxAgent (fun s ↦ normC01 (qHat₀ s)))) *
          Real.exp (-σ * t)) ∧
      Tendsto (fun t ↦ normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
        normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t)) atTop (𝓝 0) := by
  set C := (1 + 2 * P.tildeCalC i) * (2 * maxAgent (fun s ↦ normC01 (u₀ s)) + normC01 uRef₀) +
    (4 + 2 * P.tildeCalC i) *
      (maxAgent (fun s ↦ normC01 (v₀ s)) + maxAgent (fun s ↦ normC01 (qHat₀ s)))
  have hbd : ∀ {σ t : ℝ}, σ ∈ Ioo (0 : ℝ) P.lam → 0 < t →
      normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
        normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t) ≤ C * Real.exp (-σ * t) := by
    intro σ t hσ ht
    have h := theorem_3_4_closed_loop_iss P hcl i hσ.1 hσ.2 ht
    rw [normC0T_eq_zero_of_eq_zero ht.le hr0, normC0T_eq_zero_of_eq_zero ht.le hq0,
      calD_eq_zero_of_zero_disturbance P σ hf0 hd₀0 hd₁0 ht.le] at h
    linarith
  refine ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ add_nonneg (add_nonneg (add_nonneg (normC01_nonneg _)
      (normC01_nonneg _)) (normC01_nonneg _)) (normC01_nonneg _))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      hbd ⟨half_pos P.lam_pos, half_lt_self P.lam_pos⟩ ht)⟩
  simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos P.lam_pos))))

end Papers.arxiv_2605_19992

end
