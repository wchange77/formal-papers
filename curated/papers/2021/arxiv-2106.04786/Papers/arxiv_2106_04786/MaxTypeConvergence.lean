module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.LineSearchInstances
public import Papers.arxiv_2106_04786.PartialConvergence

/-!
# Partial Convergence for the Max-Type Non-Monotone Line Search

Formalization of vanishing non-monotonicity tolerances and partial asymptotic convergence for the
Grippo–Lampariello–Lucidi Max-type line search in Section 4 (`Sec:PartialConvRes`, lines 565–611)
of O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), proved under standard Lean axioms:

- Vanishing non-monotonicity tolerance (`pr;gripponuo`): for the Max-type reference rule
  $\nu_k = \max_{0 \le j \le m_k} f(x^{k-j}) - f(x^k)$ with $m_0 = 0$ and
  $m_{k+1} \le \min\{m_k + 1, M\}$, if the initial sublevel set
  $C_0 = \{x \in C : f(x) \le f(x^0)\}$ is bounded, then $\nu_k \to 0$ as $k \to \infty$
  (with $\nu_0 = 0$ deduced automatically from $m_0 = 0$).
- Stationarity of cluster points and finite-or-infinite partial convergence (Remark at line 607):
  combining `pr:statArm` and `pr;gripponuo`, an execution with the Max-type line search on a
  bounded initial sublevel set $C_0$ either stops finitely at a stationary point or generates an
  infinite trajectory whose cluster points are all stationary for minimizing $f$ over $C$.

## Main declarations

- `Papers.arxiv_2106_04786.tendsto_nu_zero_maxType`.
- `Papers.arxiv_2106_04786.isStationaryPoint_of_mapClusterPt_maxType`.
- `Papers.arxiv_2106_04786.maxType_convergence_finite_or_infinite`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 4:
  - Proposition 13 (`SGPMNonMon4Junho2021.tex:567–569`): `tendsto_nu_zero_maxType`.
  - Remark 7 (`SGPMNonMon4Junho2021.tex:607–609`): `isStationaryPoint_of_mapClusterPt_maxType`,
    `maxType_convergence_finite_or_infinite`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### Max-Type Non-Monotone Line Search Convergence (Proposition 13, Remark 7) -/

section MaxTypeConvergence

private lemma step_norm_sq_le_maxType
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {m : ℕ → ℕ}
    (hnu_eq : ∀ k, traj.nu k = maxTypeRef f traj.x m k - f (traj.x k)) (r : ℕ) :
    ‖traj.x (r + 1) - traj.x r‖ ^ 2 ≤
      (2 * p.mu * p.alphaMax / p.sigma) * (maxTypeRef f traj.x m r - f (traj.x (r + 1))) := by
  have hmu1 := h.params_admissible.one_le_mu
  have hwn_le : Matrix.weightedNorm (traj.D r) (traj.w r - traj.x r) ^ 2 ≤
      -2 * traj.alpha r * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ := by
    have h1 := inner_gradient_sub_le_neg_weightedNorm_sq hmu1 (h.D_mem r) hC_ne hC_closed hC_conv
      (h.x_mem hC_conv r) (h.alpha_pos r) (h.zeta_pos r).le (h.w_mem_inexactProjP r)
    have ha := h.alpha_pos r
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * traj.alpha r)
    have heq : 2 * traj.alpha r *
        (-(1 / (2 * traj.alpha r)) * Matrix.weightedNorm (traj.D r) (traj.w r - traj.x r) ^ 2) =
        -Matrix.weightedNorm (traj.D r) (traj.w r - traj.x r) ^ 2 := by
      field_simp [ha.ne']
    linarith
  have hnorm_wx_sq : ‖traj.w r - traj.x r‖ ^ 2 ≤
      -2 * p.mu * p.alphaMax * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ := by
    have h1 := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hmu1 (h.D_mem r)
      (traj.w r - traj.x r)
    have hdesc_le := (h.inner_gradient_sub_neg hC_ne hC_closed hC_conv r).le
    have halpha_le : traj.alpha r * (-⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ) ≤
        p.alphaMax * (-⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ) :=
      mul_le_mul_of_nonneg_right (h.alpha_bounds r).2 (neg_nonneg.mpr hdesc_le)
    calc ‖traj.w r - traj.x r‖ ^ 2
        ≤ p.mu * Matrix.weightedNorm (traj.D r) (traj.w r - traj.x r) ^ 2 := h1
      _ ≤ p.mu * (-2 * traj.alpha r * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hwn_le (zero_le_one.trans hmu1)
      _ = 2 * p.mu * (traj.alpha r * (-⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ)) := by ring
      _ ≤ 2 * p.mu * (p.alphaMax * (-⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left halpha_le (by linarith)
      _ = -2 * p.mu * p.alphaMax * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ := by ring
  have hstep_eq : traj.x (r + 1) - traj.x r = traj.tau r • (traj.w r - traj.x r) := by
    rw [h.x_succ r]; abel
  have htau_sq : ‖traj.x (r + 1) - traj.x r‖ ^ 2 ≤ traj.tau r * ‖traj.w r - traj.x r‖ ^ 2 := by
    rw [hstep_eq, norm_smul, Real.norm_of_nonneg (h.tau_pos r).le, mul_pow]
    have hpow : traj.tau r ^ 2 ≤ traj.tau r := by nlinarith [(h.tau_pos r).le, h.tau_le_one r]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have harm := h.armijo_succ r
  rw [hnu_eq r] at harm
  have hsig := h.params_admissible.sigma_pos
  have hgap : -p.sigma * traj.tau r * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ ≤
      maxTypeRef f traj.x m r - f (traj.x (r + 1)) := by linarith
  have hcomb : p.sigma * ‖traj.x (r + 1) - traj.x r‖ ^ 2 ≤
      2 * p.mu * p.alphaMax * (maxTypeRef f traj.x m r - f (traj.x (r + 1))) := by
    calc p.sigma * ‖traj.x (r + 1) - traj.x r‖ ^ 2
        ≤ p.sigma * (traj.tau r * ‖traj.w r - traj.x r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htau_sq hsig.le
      _ ≤ p.sigma * (traj.tau r *
            (-2 * p.mu * p.alphaMax * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_wx_sq (h.tau_pos r).le)
            hsig.le
      _ = 2 * p.mu * p.alphaMax *
            (-p.sigma * traj.tau r * ⟪gradient f (traj.x r), traj.w r - traj.x r⟫_ℝ) := by ring
      _ ≤ 2 * p.mu * p.alphaMax * (maxTypeRef f traj.x m r - f (traj.x (r + 1))) :=
          mul_le_mul_of_nonneg_left hgap
            (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hmu1))
              h.params_admissible.alphaMax_pos.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hsig]
  linarith [hcomb]

private lemma tendsto_obj_diff_zero_of_uniformContinuousOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C0 : Set (EuclideanSpace ℝ (Fin n))}
    (hf_unif : UniformContinuousOn f C0)
    {u v : ℕ → EuclideanSpace ℝ (Fin n)} (hu : ∀ k, u k ∈ C0) (hv : ∀ k, v k ∈ C0)
    (hnorm : Tendsto (fun k ↦ ‖u k - v k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ f (u k) - f (v k)) atTop (𝓝 0) := by
  have huc := Metric.uniformContinuousOn_iff.mp hf_unif
  rw [Metric.tendsto_atTop] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := hnorm δ hδ_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist : dist (u k) (v k) < δ := by
    rw [dist_eq_norm]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN k hk
  simpa only [Real.dist_eq, sub_zero] using hδ (u k) (hu k) (v k) (hv k) hdist

private lemma maxType_lHat_back_step_tendsto
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C0 : Set (EuclideanSpace ℝ (Fin n))} {m lHat : ℕ → ℕ} {c L : ℝ}
    (hf_unif : UniformContinuousOn f C0) (hx_mem_C0 : ∀ k, traj.x k ∈ C0)
    (hmax_lim : Tendsto (fun k ↦ maxTypeRef f traj.x m k) atTop (𝓝 L))
    (hstep_sq_le : ∀ r, ‖traj.x (r + 1) - traj.x r‖ ^ 2 ≤
      c * (maxTypeRef f traj.x m r - f (traj.x (r + 1))))
    (hlHat_lo : ∀ k, k + 1 ≤ lHat k)
    {j : ℕ} (hobj_j : Tendsto (fun k ↦ f (traj.x (lHat k - j))) atTop (𝓝 L)) :
    Tendsto (fun k ↦ ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (traj.x (lHat k - (j + 1)))) atTop (𝓝 L) := by
  have hidx_lim : Tendsto (fun k ↦ lHat k - (j + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun N ↦ ⟨N + j, fun k hk ↦ ?_⟩
    have hb := hlHat_lo k
    omega
  have hmax_prev : Tendsto (fun k ↦ maxTypeRef f traj.x m (lHat k - (j + 1))) atTop (𝓝 L) :=
    hmax_lim.comp hidx_lim
  have hsq_zero :
      Tendsto (fun k ↦ ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖ ^ 2) atTop (𝓝 0) := by
    let g : ℕ → ℝ := fun k ↦
      c * (maxTypeRef f traj.x m (lHat k - (j + 1)) - f (traj.x (lHat k - j)))
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, g] using (hmax_prev.sub hobj_j).const_mul c
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hg_lim
    filter_upwards [eventually_ge_atTop j] with k hk
    have hb := hlHat_lo k
    have heq1 : lHat k - j = (lHat k - (j + 1)) + 1 := by omega
    dsimp only [g]
    rw [heq1]
    exact hstep_sq_le (lHat k - (j + 1))
  have hnorm_zero :
      Tendsto (fun k ↦ ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hsq_zero).congr
        (fun k ↦ Real.sqrt_sq (norm_nonneg _))
  have hf_diff_zero :
      Tendsto (fun k ↦ f (traj.x (lHat k - j)) - f (traj.x (lHat k - (j + 1)))) atTop (𝓝 0) :=
    tendsto_obj_diff_zero_of_uniformContinuousOn hf_unif
      (fun k ↦ hx_mem_C0 _) (fun k ↦ hx_mem_C0 _) hnorm_zero
  have hf_prev : Tendsto (fun k ↦ f (traj.x (lHat k - (j + 1)))) atTop (𝓝 L) := by
    simpa only [sub_sub_cancel, sub_zero] using hobj_j.sub hf_diff_zero
  exact ⟨hnorm_zero, hf_prev⟩

/-- Vanishing of the non-monotonicity tolerances $\nu_k \to 0$ for an infinite inexact scaled
gradient trajectory using the Max-type reference rule
$\nu_k = \max_{0 \le j \le m_k} f(x^{k-j}) - f(x^k)$ with $m_0 = 0$ and
$m_{k+1} \le \min\{m_k + 1, M\}$ when the initial sublevel set
$C_0 = \{x \in C : f(x) \le f(x^0)\}$ is bounded. -/
theorem tendsto_nu_zero_maxType {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    {m : ℕ → ℕ} {M : ℕ} (hm0 : m 0 = 0)
    (hm_step : ∀ k, m (k + 1) ≤ min (m k + 1) M)
    (hnu_eq : ∀ k, traj.nu k = maxTypeRef f traj.x m k - f (traj.x k))
    (hC0_bdd : Bornology.IsBounded {x ∈ C | f x ≤ f (traj.x 0)}) :
    Tendsto traj.nu atTop (𝓝 0) := by
  have hm_step1 : ∀ k, m (k + 1) ≤ m k + 1 := fun k ↦ (hm_step k).trans (min_le_left _ _)
  have hm_le_M : ∀ k, m k ≤ M := fun k ↦ by
    cases k with
    | zero => simp [hm0]
    | succ k => exact (hm_step k).trans (min_le_right _ _)
  have hnu0 : traj.nu 0 = 0 := by
    obtain ⟨l, _, hl0, hmax0⟩ := exists_maxTypeIndex f traj.x m hm0 hm_step1 0
    rw [hnu_eq 0, hmax0, Nat.eq_zero_of_le_zero hl0, sub_self]
  let C0 : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ C | f x ≤ f (traj.x 0)}
  have hC0_closed : IsClosed C0 :=
    hC_closed.inter (isClosed_le hf_diff.continuous continuous_const)
  have hC0_cpt : IsCompact C0 := Metric.isCompact_of_isClosed_isBounded hC0_closed hC0_bdd
  have hanti : Antitone (fun k ↦ maxTypeRef f traj.x m k) := by
    have h1 := h.antitone_obj_add_nu hC_ne hC_closed hC_conv
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := h1 (Nat.le_succ k)
    dsimp only at hk
    rw [hnu_eq k, hnu_eq (k + 1)] at hk
    linarith
  have hx_mem_C0 : ∀ k, traj.x k ∈ C0 := fun k ↦ by
    refine ⟨h.x_mem hC_conv k, ?_⟩
    have h1 := h.antitone_obj_add_nu hC_ne hC_closed hC_conv (Nat.zero_le k)
    dsimp only at h1
    rw [hnu0, add_zero] at h1
    linarith [h.nu_nonneg k]
  have hf_unif : UniformContinuousOn f C0 :=
    hC0_cpt.uniformContinuousOn_of_continuous hf_diff.continuous.continuousOn
  obtain ⟨fmin, hfmin⟩ := hC0_cpt.bddBelow_image hf_diff.continuous.continuousOn
  have hmax_bdd : BddBelow (Set.range (fun k ↦ maxTypeRef f traj.x m k)) := by
    refine ⟨fmin, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hfmin ⟨traj.x k, hx_mem_C0 k, rfl⟩).trans (self_le_maxTypeRef f traj.x m k)
  let L : ℝ := ⨅ k, maxTypeRef f traj.x m k
  have hmax_lim : Tendsto (fun k ↦ maxTypeRef f traj.x m k) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hmax_bdd
  have hstep_sq := step_norm_sq_le_maxType h hC_ne hC_closed hC_conv hnu_eq
  classical
  let l : ℕ → ℕ := fun k ↦ Classical.choose (exists_maxTypeIndex f traj.x m hm0 hm_step1 k)
  have hl_spec : ∀ k, k - m k ≤ l k ∧ l k ≤ k ∧ maxTypeRef f traj.x m k = f (traj.x (l k)) :=
    fun k ↦ Classical.choose_spec (exists_maxTypeIndex f traj.x m hm0 hm_step1 k)
  let lHat : ℕ → ℕ := fun k ↦ l (k + M + 1)
  have hlHat_bounds : ∀ k, k + 1 ≤ lHat k ∧ lHat k ≤ k + M + 1 := fun k ↦ by
    have hsp := hl_spec (k + M + 1)
    have hm_bd := hm_le_M (k + M + 1)
    dsimp only [lHat]; omega
  have hlHat_obj : Tendsto (fun k ↦ f (traj.x (lHat k))) atTop (𝓝 L) := by
    have heq : (fun k ↦ f (traj.x (lHat k))) = (fun k ↦ maxTypeRef f traj.x m (k + M + 1)) :=
      funext fun k ↦ (hl_spec (k + M + 1)).2.2.symm
    rw [heq]
    exact hmax_lim.comp (tendsto_add_atTop_nat (M + 1))
  have hobj_back : ∀ j : ℕ, Tendsto (fun k ↦ f (traj.x (lHat k - j))) atTop (𝓝 L) := fun j ↦ by
    induction j with
    | zero => simpa only [Nat.sub_zero] using hlHat_obj
    | succ j ih =>
      exact (maxType_lHat_back_step_tendsto hf_unif hx_mem_C0 hmax_lim hstep_sq
        (fun k ↦ (hlHat_bounds k).1) ih).2
  have hstep_term_zero : ∀ j : ℕ,
      Tendsto (fun k ↦ ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖) atTop (𝓝 0) :=
    fun j ↦ (maxType_lHat_back_step_tendsto hf_unif hx_mem_C0 hmax_lim hstep_sq
      (fun k ↦ (hlHat_bounds k).1) (hobj_back j)).1
  have hx_lhat_sub_zero : Tendsto (fun k ↦ ‖traj.x (lHat k) - traj.x (k + 1)‖) atTop (𝓝 0) := by
    have hsum_zero :
        Tendsto (fun k ↦ ∑ j ∈ Finset.range M, ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖)
          atTop (𝓝 0) := by
      suffices ∀ s : Finset ℕ,
          Tendsto (fun k ↦ ∑ j ∈ s, ‖traj.x (lHat k - j) - traj.x (lHat k - (j + 1))‖)
            atTop (𝓝 0) from this (Finset.range M)
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [add_zero] using (hstep_term_zero a).add ih
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_zero
    have hb := hlHat_bounds k
    set d := lHat k - (k + 1)
    have hd_le : d ≤ M := by omega
    have htel : traj.x (lHat k) - traj.x (k + 1) =
        ∑ j ∈ Finset.range d, (traj.x (lHat k - j) - traj.x (lHat k - (j + 1))) := by
      have htel' : ∀ r : ℕ, r ≤ lHat k →
          traj.x (lHat k) - traj.x (lHat k - r) =
            ∑ j ∈ Finset.range r, (traj.x (lHat k - j) - traj.x (lHat k - (j + 1))) := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hr)]; abel
      simpa only [d, show lHat k - (lHat k - (k + 1)) = k + 1 by omega] using htel' d (by omega)
    rw [htel]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hd_le) fun _ _ _ ↦ norm_nonneg _)
  have hf_diff_zero :
      Tendsto (fun k ↦ f (traj.x (lHat k)) - f (traj.x (k + 1))) atTop (𝓝 0) :=
    tendsto_obj_diff_zero_of_uniformContinuousOn hf_unif
      (fun k ↦ hx_mem_C0 _) (fun k ↦ hx_mem_C0 _) hx_lhat_sub_zero
  have hf_succ_lim : Tendsto (fun k ↦ f (traj.x (k + 1))) atTop (𝓝 L) := by
    simpa only [sub_sub_cancel, sub_zero] using hlHat_obj.sub hf_diff_zero
  have hf_lim : Tendsto (fun k ↦ f (traj.x k)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mp hf_succ_lim
  rw [funext hnu_eq]
  simpa only [sub_self] using hmax_lim.sub hf_lim

/-- Cluster-point stationarity for an infinite Max-type non-monotone inexact scaled gradient
trajectory on a bounded initial sublevel set $C_0 = \{x \in C : f(x) \le f(x^0)\}$. -/
theorem isStationaryPoint_of_mapClusterPt_maxType {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) {m : ℕ → ℕ} {M : ℕ}
    (hm0 : m 0 = 0) (hm_step : ∀ k, m (k + 1) ≤ min (m k + 1) M)
    (hnu_eq : ∀ k, traj.nu k = maxTypeRef f traj.x m k - f (traj.x k))
    (hC0_bdd : Bornology.IsBounded {x ∈ C | f x ≤ f (traj.x 0)})
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_clust : MapClusterPt xBar atTop traj.x) :
    IsStationaryPoint f C xBar :=
  isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero h hC_ne hC_closed hC_conv hf_diff
    hf_grad_cont (tendsto_nu_zero_maxType h hC_ne hC_closed hC_conv hf_diff hm0 hm_step
      hnu_eq hC0_bdd) hxBar_clust

/-- Partial asymptotic convergence for the Max-type non-monotone line search on a bounded initial
sublevel set $C_0 = \{x \in C : f(x) \le f(x^0)\}$: an execution either terminates finitely at a
stationary point of minimizing $f$ over $C$, or generates an infinite trajectory whose cluster
points are all stationary for minimizing $f$ over $C$. -/
theorem maxType_convergence_finite_or_infinite
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (gradient f))
    {m : ℕ → ℕ} {M : ℕ} (hm0 : m 0 = 0)
    (hm_step : ∀ k, m (k + 1) ≤ min (m k + 1) M)
    (hnu_eq : ∀ k, traj.nu k = maxTypeRef f traj.x m k - f (traj.x k))
    (hC0_bdd : Bornology.IsBounded {x ∈ C | f x ≤ f (traj.x 0)})
    (hrun : (∃ K : ℕ, traj.IsFiniteStop f C p K) ∨ traj.IsAlgRun f C p) :
    (∃ K : ℕ, traj.IsFiniteStop f C p K ∧ IsStationaryPoint f C (traj.x K)) ∨
      (traj.IsAlgRun f C p ∧
        ∀ xBar : EuclideanSpace ℝ (Fin n),
          MapClusterPt xBar atTop traj.x → IsStationaryPoint f C xBar) := by
  rcases hrun with ⟨K, hstop⟩ | hinf
  · exact Or.inl ⟨K, hstop, hstop.isStationaryPoint hC_ne hC_closed hC_conv⟩
  · exact Or.inr ⟨hinf, fun _ hxBar ↦
      isStationaryPoint_of_mapClusterPt_maxType hinf hC_ne hC_closed hC_conv hf_diff
        hf_grad_cont hm0 hm_step hnu_eq hC0_bdd hxBar⟩

end MaxTypeConvergence

end Papers.arxiv_2106_04786
