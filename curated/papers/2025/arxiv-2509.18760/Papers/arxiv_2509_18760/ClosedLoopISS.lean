module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Johannes Köhler,
   Melanie N. Zeilinger, "Guaranteed Robust Nonlinear MPC via Disturbance Feedback",
   arXiv:2509.18760, https://arxiv.org/abs/2509.18760. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18760.Stability

/-!
# Closed-Loop Input-to-State Stability and Step-Zero Linearization Remainder

Explicit one-step value-function dissipation, step-zero nominal linearization remainder, uniform
positive lower bound on $\sigma(z, v, \tau)$ over the compact constraint polytope, and regional
discrete-time input-to-state stability (ISS) guarantees for *Guaranteed Robust Nonlinear MPC via
Disturbance Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.stepZeroRemainder`, `Papers.arxiv_2509_18760.exists_pos_le_sigma`,
  `Papers.arxiv_2509_18760.rmpcPerturbationGain`,
  `Papers.arxiv_2509_18760.optimalValue_step_dissipation_le_rmpcPerturbationGain`,
  `Papers.arxiv_2509_18760.optimalValue_step_dissipation_explicit`,
  `Papers.arxiv_2509_18760.exists_optimalValue_step_dissipation`: step-zero linearization
  mismatch, uniform positive lower bound on $\sigma$, closed-form perturbation gain, and explicit
  one-step value difference bounds.
- `Papers.arxiv_2509_18760.iss_of_stepZeroRemainder_bound`,
  `Papers.arxiv_2509_18760.iss_of_zero_stepZeroRemainder`,
  `Papers.arxiv_2509_18760.iss_of_anchored_stepZero`,
  `Papers.arxiv_2509_18760.iss_of_linear_dynamics`,
  `Papers.arxiv_2509_18760.exists_optimal_selector_iss_of_linear_dynamics`: regional
  ISS-Lyapunov and discrete-time ISS theorems, including unconditional ISS for linear dynamics and
  dominated or anchored nonlinear regimes.

## Source correspondence

- §IV-B Stability (`\label{sec:stab}`, `root.tex` lines 389–426):
  `stepZeroRemainder`, `exists_pos_le_sigma`, `rmpcPerturbationGain`,
  `optimalValue_step_dissipation_le_rmpcPerturbationGain`,
  `optimalValue_step_dissipation_explicit`, `exists_optimalValue_step_dissipation`,
  `iss_of_stepZeroRemainder_bound`, `iss_of_zero_stepZeroRemainder`, `iss_of_anchored_stepZero`,
  `iss_of_linear_dynamics`, `exists_optimal_selector_iss_of_linear_dynamics`.

## Formalization Notes

- In the proof of `\label{thm:iss}` (`arXiv:2509.18760v1`, lines 413–416), the equivalent
  disturbance $\bar{w}$ in `\label{eq:w_bar}` absorbs both $E(x_t, u_t) w_t$ and the step-zero
  nominal linearization mismatch
  $f(x_t, u_t) - \bigl(f(z_0^\star, v_0^\star) + A(z_0^\star, v_0^\star)\psi_0^{\mathrm{x}\star} +
  B(z_0^\star, v_0^\star)\psi_0^{\mathrm{u}\star}\bigr)$ (`stepZeroRemainder`), which vanishes
  for linear $f$ or when $z_0^\star = x_t$. Here
  `optimalValue_step_dissipation_le_rmpcPerturbationGain` and
  `optimalValue_step_dissipation_explicit` retain `‖stepZeroRemainder f x cand‖` explicitly,
  yielding unconditional ISS for linear systems (`iss_of_linear_dynamics`) as well as ISS when
  `stepZeroRemainder` vanishes or is dominated by $x_t^\top Q x_t$
  (`iss_of_zero_stepZeroRemainder`, `iss_of_anchored_stepZero`,
  `iss_of_stepZeroRemainder_bound`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2509_18760

/-! ## §IV-B Step-Zero Linearization Remainder, Uniform Lower Bound on σ, and Dissipation -/

section Dissipation

/-- Step-zero nominal linearization mismatch
$r_0(x, \mathrm{cand}) = f(x, v_0 + \psi_0^{\mathrm{u}}) -
\bigl(f(z_0, v_0) + A(z_0, v_0)\psi_0^{\mathrm{x}} + B(z_0, v_0)\psi_0^{\mathrm{u}}\bigr)$. -/
noncomputable def stepZeroRemainder {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (cand : RMPCCandidate nx nu) : Fin nx → ℝ :=
  f (x, rmpcFeedbackInput cand) -
    (f (cand.z 0, cand.v 0) +
      ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0))

theorem stepZeroRemainder_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (cand : RMPCCandidate nx nu) :
    stepZeroRemainder f x cand =
      f (x, rmpcFeedbackInput cand) -
        (f (cand.z 0, cand.v 0) +
          ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0)) :=
  rfl

/-- If the nominal trajectory is anchored at the current state (`cand.z 0 = x`) and
`cand.ψu 0 = 0`, then `stepZeroRemainder f x cand = 0`. -/
theorem stepZeroRemainder_eq_zero_of_z0_eq {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hz0 : cand.z 0 = x) (hψ0 : cand.ψx 0 = x - cand.z 0) (hψu0 : cand.ψu 0 = 0) :
    stepZeroRemainder f x cand = 0 := by
  have hdx : cand.ψx 0 = 0 := by rw [hψ0, hz0, sub_self]
  have hu : rmpcFeedbackInput cand = cand.v 0 := by
    rw [rmpcFeedbackInput_def, hψu0, add_zero]
  rw [stepZeroRemainder_def, hz0, hu, hdx, hψu0, ltvStep_def]
  simp

private noncomputable def linearStepCLM {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    ((Fin nx → ℝ) × (Fin nu → ℝ)) →L[ℝ] (Fin nx → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin' A).comp (LinearMap.fst ℝ (Fin nx → ℝ) (Fin nu → ℝ)) +
      (Matrix.toLin' B).comp (LinearMap.snd ℝ (Fin nx → ℝ) (Fin nu → ℝ)))

/-- For affine/linear dynamics $f(x, u) = A x + B u$, `stepZeroRemainder f x cand = 0` for every
`cand` satisfying $\psi_0^{\mathrm{x}} = x - z_0$. -/
theorem stepZeroRemainder_eq_zero_of_linear {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hψ0 : cand.ψx 0 = x - cand.z 0) :
    stepZeroRemainder (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) x cand = 0 := by
  let f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ) := fun p ↦ A *ᵥ p.1 + B *ᵥ p.2
  have hhas : HasFDerivAt f (linearStepCLM A B) (cand.z 0, cand.v 0) :=
    (linearStepCLM A B).hasFDerivAt
  have hltv : ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0) =
      A *ᵥ cand.ψx 0 + B *ᵥ cand.ψu 0 := by
    rw [ltvStep_eq_fderiv, hhas.fderiv]
    rfl
  rw [stepZeroRemainder_def]
  change (A *ᵥ x + B *ᵥ rmpcFeedbackInput cand) -
      ((A *ᵥ cand.z 0 + B *ᵥ cand.v 0) +
        ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0)) = 0
  rw [hltv, hψ0, rmpcFeedbackInput_def, mulVec_sub, mulVec_add]
  abel

private lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ s.inf' hs fun i ↦ g i a) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s ha hsne ih =>
    have hEq : (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) fun i ↦ g i x) =
        fun x ↦ min (g a x) (s.inf' hsne fun i ↦ g i x) := by
      ext x
      rw [Finset.inf'_cons]
    rw [hEq]
    exact (hg a (Finset.mem_cons_self a s)).min (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Every $C^2$ system with continuous $E$ and pointwise invertible $E(x, u)$ admits a strictly
positive uniform lower bound $\sigma_{\min} > 0$ such that $\sigma_{\min} \le \sigma_i(z, v, \tau)$
for all $(z, v) \in \mathcal{C}$, $\tau \ge 0$, and $i \in \{1, \dots, n_{\mathrm{x}}\}$. -/
theorem exists_pos_le_sigma {nx nu nc : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ) :
    ∃ σ_min : ℝ, 0 < σ_min ∧
      ∀ z v τ, (z, v) ∈ constraintPolytope c b → 0 ≤ τ →
        ∀ i : Fin nx, σ_min ≤ σ z v τ i := by
  rcases Nat.eq_zero_or_pos nx with rfl | hnx
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin nx) := Fin.pos_iff_nonempty.mp hnx
    let rowNorm : ((Fin nx → ℝ) × (Fin nu → ℝ)) → ℝ :=
      fun p ↦ Finset.univ.inf' Finset.univ_nonempty fun i : Fin nx ↦ ∑ j : Fin nx, |E p i j|
    have hrow_cont : Continuous rowNorm :=
      continuous_finset_inf'_real Finset.univ Finset.univ_nonempty fun i _ ↦
        continuous_finsetSum _ fun j _ ↦
          continuous_abs.comp ((continuous_apply j).comp
            ((continuous_apply i).comp hsys.continuous_E))
    have hrow_pos : ∀ p, 0 < rowNorm p := by
      intro p
      refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ ∑ j : Fin nx, |E p i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum0 : ∑ j : Fin nx, |E p i j| = 0 := le_antisymm hle hnonneg
      have hrow0 : ∀ j : Fin nx, E p i j = 0 := fun j ↦ by
        have habs0 : |E p i j| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 j (Finset.mem_univ j)
        exact abs_eq_zero.mp habs0
      have hdet0 : (E p).det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow0
      exact (hsys.isUnit_det_E p.1 p.2).ne_zero hdet0
    obtain ⟨p₀, _, hp₀_min⟩ :=
      hadm.isCompact.exists_isMinOn ⟨(0, 0), hadm.zero_mem⟩ hrow_cont.continuousOn
    refine ⟨rowNorm p₀, hrow_pos p₀, fun z v τ hzv hτ i ↦ ?_⟩
    have h1 : rowNorm p₀ ≤ rowNorm (z, v) := hp₀_min hzv
    have h2 : rowNorm (z, v) ≤ ∑ j : Fin nx, |E (z, v) i j| :=
      Finset.inf'_le _ (Finset.mem_univ i)
    exact h1.trans (h2.trans (hσ.row_l1_le_sigma hzv hτ i))

private lemma exists_wbar_norm_le_and_eq {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ}
    (hT : 0 < T)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwt : wt ∈ unitInfBall nx)
    {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lower : ∀ z v τ, (z, v) ∈ constraintPolytope c b → 0 ≤ τ →
      ∀ i : Fin nx, σ_min ≤ σ z v τ i) :
    ∃ wbar ∈ unitInfBall nx,
      cand.Φx 1 0 *ᵥ wbar =
        nonlinearStep f E xt (rmpcFeedbackInput cand) wt - cand.z 1 - cand.ψx 1 ∧
      ‖wbar‖ ≤ σ_min⁻¹ *
        (‖stepZeroRemainder f xt cand‖ + matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) := by
  let hlit := hfeas.toLiteral
  let s : Fin nx → ℝ := σ (cand.z 0) (cand.v 0) (cand.τ 0)
  have hzv : (cand.z 0, cand.v 0) ∈ constraintPolytope c b := hfeas.nominal_mem hT
  have hτ0_nn : 0 ≤ cand.τ 0 := hlit.tau_nonneg hT
  have hs_min : ∀ i : Fin nx, σ_min ≤ s i := hσ_lower _ _ _ hzv hτ0_nn
  have hs_ne : ∀ i : Fin nx, s i ≠ 0 := fun i ↦ (hσ_min.trans_le (hs_min i)).ne'
  obtain ⟨w0, hw0, hw0_eq⟩ := exists_equiv_disturbance hσ hT hfeas hwt
  let rhs : Fin nx → ℝ :=
    nonlinearStep f E xt (rmpcFeedbackInput cand) wt -
      (f (cand.z 0, cand.v 0) +
        ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0))
  have hdiag_eq : Matrix.diagonal s *ᵥ w0 = rhs := by simpa [s, rhs] using hw0_eq.1
  let wbar : Fin nx → ℝ := fun i ↦ rhs i / s i
  have hwbar_eq_w0 : ∀ i : Fin nx, wbar i = w0 i := fun i ↦ by
    have hi : s i * w0 i = rhs i := by simpa [mulVec_diagonal] using congr_fun hdiag_eq i
    simp [wbar, ← hi, hs_ne i]
  have hwbar_ball : wbar ∈ unitInfBall nx := by
    rw [mem_unitInfBall_iff] at hw0 ⊢
    intro i; rw [hwbar_eq_w0 i]; exact hw0 i
  have hwbar_step : cand.Φx 1 0 *ᵥ wbar =
      nonlinearStep f E xt (rmpcFeedbackInput cand) wt - cand.z 1 - cand.ψx 1 := by
    have heq : wbar = w0 := funext hwbar_eq_w0
    rw [heq]; exact hw0_eq.2
  have hrhs_eq : rhs = stepZeroRemainder f xt cand + E (xt, rmpcFeedbackInput cand) *ᵥ wt := by
    ext i
    simp only [rhs, stepZeroRemainder_def, nonlinearStep_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hrhs_norm : ‖rhs‖ ≤
      ‖stepZeroRemainder f xt cand‖ + matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖ := by
    rw [hrhs_eq]
    exact (norm_add_le _ _).trans (add_le_add_right
      (norm_mulVec_le_matInfNorm_mul_norm (E (xt, rmpcFeedbackInput cand)) wt) _)
  have hwbar_norm : ‖wbar‖ ≤ σ_min⁻¹ *
      (‖stepZeroRemainder f xt cand‖ + matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) := by
    have hE_nn : 0 ≤ matInfNorm (E (xt, rmpcFeedbackInput cand)) := matInfNorm_nonneg _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, show wbar i = rhs i / s i from rfl, abs_div,
      abs_of_pos (hσ_min.trans_le (hs_min i)), div_eq_inv_mul]
    have hinv_le : (s i)⁻¹ ≤ σ_min⁻¹ := inv_anti₀ hσ_min (hs_min i)
    have hrhs_i : |rhs i| ≤ ‖rhs‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm rhs i
    calc (s i)⁻¹ * |rhs i|
        ≤ σ_min⁻¹ * ‖rhs‖ :=
          mul_le_mul hinv_le hrhs_i (abs_nonneg _) (inv_nonneg.mpr hσ_min.le)
      _ ≤ σ_min⁻¹ * (‖stepZeroRemainder f xt cand‖ +
            matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) :=
          mul_le_mul_of_nonneg_left hrhs_norm (inv_nonneg.mpr hσ_min.le)
  exact ⟨wbar, hwbar_ball, hwbar_step, hwbar_norm⟩

private lemma feasible_center_and_col0_bounds {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ} {xt : Fin nx → ℝ}
    {cand : RMPCCandidate nx nu} {R_C : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand) :
    (∀ k < T, ‖cand.z k + cand.ψx k‖ ≤ R_C ∧ ‖cand.v k + cand.ψu k‖ ≤ R_C) ∧
    ‖cand.ψx T‖ ≤ R_C ∧
    (∀ k < T, 0 < k → matInfNorm (cand.Φx k 0) ≤ nx * R_C ∧
      matInfNorm (cand.Φu k 0) ≤ nx * R_C) ∧
    (0 < T → matInfNorm (cand.Φx T 0) ≤ nx * R_C) := by
  have hlit := hfeas.toLiteral
  have hstage : ∀ k < T, ‖cand.z k + cand.ψx k‖ ≤ R_C ∧ ‖cand.v k + cand.ψu k‖ ≤ R_C := by
    intro k hk
    have hmem := hC_bound _ (hlit.jointTube_subset_constraintPolytope hk _
      (jointTube_center_mem _ _ _ _ _ _ k))
    exact ⟨(le_max_left _ _).trans hmem, (le_max_right _ _).trans hmem⟩
  have hψT_mem : cand.ψx T ∈ terminalPolytope cf bf :=
    hlit.stateTube_terminal_subset _ (mem_stateTube_iff.mpr
      ⟨fun _ ↦ 0, fun _ _ ↦ zero_mem_unitInfBall nx, by simp⟩)
  have hψT : ‖cand.ψx T‖ ≤ R_C :=
    (le_max_left _ ‖Kf *ᵥ cand.ψx T‖).trans (hC_bound _ (hRPI.state_input_mem hψT_mem))
  have hRC_nn : 0 ≤ R_C := (norm_nonneg _).trans hψT
  have hmat_of_entry : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin nx) ℝ),
      (∀ r col, |M r col| ≤ R_C) → matInfNorm M ≤ nx * R_C := by
    intro m M hM
    rw [matInfNorm_le_iff (by positivity)]
    intro r
    calc (∑ col : Fin nx, |M r col|) ≤ ∑ _col : Fin nx, R_C :=
        Finset.sum_le_sum fun col _ ↦ hM r col
      _ = nx * R_C := by simp
  refine ⟨hstage, hψT, fun k hk hk0 ↦ ⟨?_, ?_⟩, fun hT0 ↦ ?_⟩
  · refine hmat_of_entry (cand.Φx k 0) (matrix_entry_le_of_sum_ball R_C k
      (cand.z k + cand.ψx k) (cand.Φx k) (fun d hd ↦ ?_) hk0)
    let q := (cand.z k + cand.ψx k + ∑ i ∈ Finset.range k, cand.Φx k i *ᵥ d i,
      cand.v k + cand.ψu k + ∑ i ∈ Finset.range k, cand.Φu k i *ᵥ d i)
    have hq : q ∈ jointTube (cand.z k) (cand.ψx k) (cand.v k) (cand.ψu k)
        (cand.Φx k) (cand.Φu k) k := mem_jointTube_iff.mpr ⟨d, hd, rfl, rfl⟩
    exact (le_max_left _ _).trans (hC_bound q (hlit.jointTube_subset_constraintPolytope hk q hq))
  · refine hmat_of_entry (cand.Φu k 0) (matrix_entry_le_of_sum_ball R_C k
      (cand.v k + cand.ψu k) (cand.Φu k) (fun d hd ↦ ?_) hk0)
    let q := (cand.z k + cand.ψx k + ∑ i ∈ Finset.range k, cand.Φx k i *ᵥ d i,
      cand.v k + cand.ψu k + ∑ i ∈ Finset.range k, cand.Φu k i *ᵥ d i)
    have hq : q ∈ jointTube (cand.z k) (cand.ψx k) (cand.v k) (cand.ψu k)
        (cand.Φx k) (cand.Φu k) k := mem_jointTube_iff.mpr ⟨d, hd, rfl, rfl⟩
    exact (le_max_right _ _).trans (hC_bound q (hlit.jointTube_subset_constraintPolytope hk q hq))
  · refine hmat_of_entry (cand.Φx T 0) (matrix_entry_le_of_sum_ball R_C T
      (cand.ψx T) (cand.Φx T) (fun d hd ↦ ?_) hT0)
    have hy : 0 + cand.ψx T + ∑ i ∈ Finset.range T, cand.Φx T i *ᵥ d i ∈
        stateTube 0 (cand.ψx T) (cand.Φx T) T := mem_stateTube_iff.mpr ⟨d, hd, rfl⟩
    have hy' : cand.ψx T + ∑ i ∈ Finset.range T, cand.Φx T i *ᵥ d i ∈ terminalPolytope cf bf := by
      simpa only [zero_add] using hlit.stateTube_terminal_subset _ hy
    exact (le_max_left _ (‖Kf *ᵥ _‖)).trans (hC_bound _ (hRPI.state_input_mem hy'))

private lemma quadForm_perturbation_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (y d : Fin n → ℝ) :
    (y + d) ⬝ᵥ (M *ᵥ (y + d)) - y ⬝ᵥ (M *ᵥ y) ≤
      (2 * n * matInfNorm M * ‖y‖) * ‖d‖ + (n * matInfNorm M) * ‖d‖ ^ 2 := by
  have hsym : d ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ d) := by
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
    calc d ⬝ᵥ (M *ᵥ y) = (d ᵥ* M) ⬝ᵥ y := dotProduct_mulVec d M y
      _ = (Mᵀ *ᵥ d) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
      _ = (M *ᵥ d) ⬝ᵥ y := by rw [hMt]
      _ = y ⬝ᵥ (M *ᵥ d) := dotProduct_comm _ _
  have hexpand : (y + d) ⬝ᵥ (M *ᵥ (y + d)) - y ⬝ᵥ (M *ᵥ y) =
      2 * (y ⬝ᵥ (M *ᵥ d)) + d ⬝ᵥ (M *ᵥ d) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]
    ring
  have hcross : |y ⬝ᵥ (M *ᵥ d)| ≤ (n * matInfNorm M * ‖y‖) * ‖d‖ := by
    calc |y ⬝ᵥ (M *ᵥ d)| = |∑ i : Fin n, y i * (M *ᵥ d) i| := by rfl
      _ ≤ ∑ i : Fin n, |y i * (M *ᵥ d) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |y i| * |(M *ᵥ d) i| := by simp_rw [abs_mul]
      _ ≤ ∑ _i : Fin n, ‖y‖ * ‖M *ᵥ d‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ d) i)
            (abs_nonneg _) (norm_nonneg _)
      _ = n * (‖y‖ * ‖M *ᵥ d‖) := by simp
      _ ≤ n * (‖y‖ * (matInfNorm M * ‖d‖)) := by
          gcongr; exact norm_mulVec_le_matInfNorm_mul_norm M d
      _ = (n * matInfNorm M * ‖y‖) * ‖d‖ := by ring
  have hdd : d ⬝ᵥ (M *ᵥ d) ≤ (n * matInfNorm M) * ‖d‖ ^ 2 := by
    calc d ⬝ᵥ (M *ᵥ d) ≤ |d ⬝ᵥ (M *ᵥ d)| := le_abs_self _
      _ ≤ (n * matInfNorm M * ‖d‖) * ‖d‖ := by
          calc |d ⬝ᵥ (M *ᵥ d)| = |∑ i : Fin n, d i * (M *ᵥ d) i| := rfl
            _ ≤ ∑ i : Fin n, |d i * (M *ᵥ d) i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin n, |d i| * |(M *ᵥ d) i| := by simp_rw [abs_mul]
            _ ≤ ∑ _i : Fin n, ‖d‖ * ‖M *ᵥ d‖ := Finset.sum_le_sum fun i _ ↦
                mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ d) i)
                  (abs_nonneg _) (norm_nonneg _)
            _ = n * (‖d‖ * ‖M *ᵥ d‖) := by simp
            _ ≤ n * (‖d‖ * (matInfNorm M * ‖d‖)) := by
                gcongr; exact norm_mulVec_le_matInfNorm_mul_norm M d
            _ = (n * matInfNorm M * ‖d‖) * ‖d‖ := by ring
      _ = (n * matInfNorm M) * ‖d‖ ^ 2 := by ring
  rw [hexpand]
  linarith [(le_abs_self (y ⬝ᵥ (M *ᵥ d))).trans hcross]

private lemma quad_perturbation_in_wbar {m nx : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.IsHermitian) {y d : Fin m → ℝ} {R_C nw : ℝ}
    (hRC : 0 ≤ R_C) (hy : ‖y‖ ≤ R_C) (hd : ‖d‖ ≤ (nx * R_C) * nw)
    (hnw0 : 0 ≤ nw) (hnw1 : nw ≤ 1) :
    (y + d) ⬝ᵥ (M *ᵥ (y + d)) - y ⬝ᵥ (M *ᵥ y) ≤
      (2 * (m * matInfNorm M) * nx * R_C ^ 2 + (m * matInfNorm M) * (nx * R_C) ^ 2) * nw := by
  have hMnn : 0 ≤ (m : ℝ) * matInfNorm M := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg M)
  have hbound := quadForm_perturbation_bound M hM y d
  have h1 : 2 * ↑m * matInfNorm M * ‖y‖ * ‖d‖ ≤
      2 * (↑m * matInfNorm M) * ↑nx * R_C ^ 2 * nw := by
    have ha : 0 ≤ 2 * (m : ℝ) * matInfNorm M :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (matInfNorm_nonneg M)
    calc 2 * ↑m * matInfNorm M * ‖y‖ * ‖d‖
        ≤ 2 * ↑m * matInfNorm M * R_C * ((nx * R_C) * nw) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy ha) hd (norm_nonneg _) (mul_nonneg ha hRC)
      _ = 2 * (↑m * matInfNorm M) * ↑nx * R_C ^ 2 * nw := by ring
  have h2 : ↑m * matInfNorm M * ‖d‖ ^ 2 ≤ (↑m * matInfNorm M) * (↑nx * R_C) ^ 2 * nw := by
    have hsq : ‖d‖ ^ 2 ≤ ((nx * R_C) * nw) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hnw_sq : nw ^ 2 ≤ nw := by nlinarith
    have hmul_sq : ((nx : ℝ) * R_C * nw) ^ 2 = (nx * R_C) ^ 2 * nw ^ 2 := by ring
    have hstep1 : (m : ℝ) * matInfNorm M * ‖d‖ ^ 2 ≤
        (m : ℝ) * matInfNorm M * ((nx * R_C) ^ 2 * nw ^ 2) := by
      rw [← hmul_sq]
      exact mul_le_mul_of_nonneg_left hsq hMnn
    have hstep2 : (m : ℝ) * matInfNorm M * ((nx * R_C) ^ 2 * nw ^ 2) ≤
        (m : ℝ) * matInfNorm M * ((nx * R_C) ^ 2 * nw) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnw_sq (sq_nonneg _)) hMnn
    linarith [hstep1, hstep2]
  linarith

private lemma shiftedCandidate_cost_diff_le {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wbar : Fin nx → ℝ}
    {R_C : ℝ} (hRC : 0 ≤ R_C)
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hT : 0 < T)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwbar : wbar ∈ unitInfBall nx) :
    let sc := shiftedCandidate f σ (terminalPolytope cf bf) Kf T cand wbar
    let gain : ℝ :=
      (T : ℝ) * (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
          (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) +
        (2 * (nx * matInfNorm P) * nx * R_C ^ 2 + (nx * matInfNorm P) * (nx * R_C) ^ 2)
    sc.cost Q R P T - cand.cost Q R P T ≤
      -stageCost Q R xt (rmpcFeedbackInput cand) + gain * ‖wbar‖ := by
  intro sc gain
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  have hlit := hfeas.toLiteral
  obtain ⟨hstage_b, hψT_b, hΦ_b, hΦT_b⟩ :=
    feasible_center_and_col0_bounds hC_bound hRPI hfeas
  have hwbar_le1 : ‖wbar‖ ≤ 1 := norm_le_one_of_mem_unitInfBall hwbar
  have hwbar_nn : 0 ≤ ‖wbar‖ := norm_nonneg wbar
  have hstage_sum_diff :
      (∑ k ∈ Finset.range T',
          stageCost Q R (sc.z k + sc.ψx k) (sc.v k + sc.ψu k)) -
        (∑ k ∈ Finset.range T',
          stageCost Q R (cand.z (k + 1) + cand.ψx (k + 1))
            (cand.v (k + 1) + cand.ψu (k + 1))) ≤
        (T' : ℝ) * (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
          (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) * ‖wbar‖ := by
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ k ∈ Finset.range T',
        stageCost Q R (sc.z k + sc.ψx k) (sc.v k + sc.ψu k) -
          stageCost Q R (cand.z (k + 1) + cand.ψx (k + 1))
            (cand.v (k + 1) + cand.ψu (k + 1)) ≤
          (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
            (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) * ‖wbar‖ := by
      intro k hk
      have hkT' : k < T' := Finset.mem_range.mp hk
      have hk1 : k + 1 < T' + 1 := Nat.succ_lt_succ hkT'
      have hsc_x : sc.z k + sc.ψx k =
          (cand.z (k + 1) + cand.ψx (k + 1)) + cand.Φx (k + 1) 0 *ᵥ wbar := by
        simp only [sc, shiftedCandidate_z, shiftedCandidate_ψx, Nat.lt_succ_of_lt hkT',
          ↓reduceIte]
        abel
      have hsc_u : sc.v k + sc.ψu k =
          (cand.v (k + 1) + cand.ψu (k + 1)) + cand.Φu (k + 1) 0 *ᵥ wbar := by
        simp only [sc, shiftedCandidate_v, shiftedCandidate_ψu, hk1, ↓reduceIte]
        abel
      obtain ⟨hzx_le, hvu_le⟩ := hstage_b (k + 1) hk1
      obtain ⟨hΦx_le, hΦu_le⟩ := hΦ_b (k + 1) hk1 (Nat.succ_pos k)
      have hdx_le : ‖cand.Φx (k + 1) 0 *ᵥ wbar‖ ≤ (nx * R_C) * ‖wbar‖ :=
        (norm_mulVec_le_matInfNorm_mul_norm _ _).trans
          (mul_le_mul_of_nonneg_right hΦx_le hwbar_nn)
      have hdu_le : ‖cand.Φu (k + 1) 0 *ᵥ wbar‖ ≤ (nx * R_C) * ‖wbar‖ :=
        (norm_mulVec_le_matInfNorm_mul_norm _ _).trans
          (mul_le_mul_of_nonneg_right hΦu_le hwbar_nn)
      have hQx := quad_perturbation_in_wbar Q hQ.isHermitian hRC hzx_le hdx_le hwbar_nn hwbar_le1
      have hRu := quad_perturbation_in_wbar R hR.isHermitian hRC hvu_le hdu_le hwbar_nn hwbar_le1
      rw [stageCost_def, stageCost_def, hsc_x, hsc_u]
      linarith
    exact (Finset.sum_le_sum hterm_le).trans_eq (by simp [mul_assoc])
  have hterm_tail_diff :
      stageCost Q R (sc.z T' + sc.ψx T') (sc.v T' + sc.ψu T') +
          terminalCost P (sc.z (T' + 1) + sc.ψx (T' + 1)) -
        terminalCost P (cand.z (T' + 1) + cand.ψx (T' + 1)) ≤
        (2 * (nx * matInfNorm P) * nx * R_C ^ 2 + (nx * matInfNorm P) * (nx * R_C) ^ 2) *
          ‖wbar‖ := by
    let y : Fin nx → ℝ := cand.ψx (T' + 1)
    let d : Fin nx → ℝ := cand.Φx (T' + 1) 0 *ᵥ wbar
    have hzT : cand.z (T' + 1) = 0 := hlit.z_terminal
    have hsc_zT' : sc.z T' = 0 := by simp [sc, shiftedCandidate_z, hzT]
    have hsc_vT' : sc.v T' = 0 := by simp [sc, shiftedCandidate_v]
    have hsc_ψxT' : sc.ψx T' = y + d := by simp [sc, shiftedCandidate_ψx, y, d]
    have hsc_ψuT' : sc.ψu T' = Kf *ᵥ (y + d) := by simp [sc, shiftedCandidate_ψu, y, d]
    have hsc_zT1 : sc.z (T' + 1) = 0 := by simp [sc, shiftedCandidate_z]
    have hsc_ψxT1 : sc.ψx (T' + 1) = closedLoopTerminalMat f Kf *ᵥ (y + d) := by
      simp [sc, shiftedCandidate_ψx, y, d]
    have hlyap_yd := hLyap.quadratic_le (y + d)
    have hdiff1 : stageCost Q R (sc.z T' + sc.ψx T') (sc.v T' + sc.ψu T') +
          terminalCost P (sc.z (T' + 1) + sc.ψx (T' + 1)) -
          terminalCost P (cand.z (T' + 1) + cand.ψx (T' + 1)) ≤
        terminalCost P (y + d) - terminalCost P y := by
      rw [hsc_zT', hsc_vT', hsc_ψxT', hsc_ψuT', hsc_zT1, hsc_ψxT1, hzT, zero_add, zero_add,
        zero_add, zero_add]
      linarith
    have hd_le : ‖d‖ ≤ (nx * R_C) * ‖wbar‖ :=
      (norm_mulVec_le_matInfNorm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hΦT_b (Nat.succ_pos T')) hwbar_nn)
    exact hdiff1.trans
      (quad_perturbation_in_wbar P hP.isHermitian hRC hψT_b hd_le hwbar_nn hwbar_le1)
  have hsc_split : sc.cost Q R P (T' + 1) =
      (∑ k ∈ Finset.range T', stageCost Q R (sc.z k + sc.ψx k) (sc.v k + sc.ψu k)) +
        stageCost Q R (sc.z T' + sc.ψx T') (sc.v T' + sc.ψu T') +
        terminalCost P (sc.z (T' + 1) + sc.ψx (T' + 1)) := by
    rw [RMPCCandidate.cost_def, rmpcCost_def, Finset.sum_range_succ, add_assoc]
  have hcand_split : cand.cost Q R P (T' + 1) =
      stageCost Q R xt (rmpcFeedbackInput cand) +
        (∑ k ∈ Finset.range T',
          stageCost Q R (cand.z (k + 1) + cand.ψx (k + 1))
            (cand.v (k + 1) + cand.ψu (k + 1))) +
        terminalCost P (cand.z (T' + 1) + cand.ψx (T' + 1)) := by
    have hx0 : cand.z 0 + cand.ψx 0 = xt := by rw [hlit.ψx_zero]; abel
    rw [RMPCCandidate.cost_def, rmpcCost_def, Finset.sum_range_succ', hx0, ← rmpcFeedbackInput_def,
      add_comm (∑ k ∈ Finset.range T', _)]
  have hT'_le_T : (T' : ℝ) ≤ ((T' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T'
  have hC1_nn : 0 ≤ 2 * (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * ↑nx * R_C ^ 2 +
      (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * (↑nx * R_C) ^ 2 := by
    have hQ_nn : 0 ≤ (nx : ℝ) * matInfNorm Q := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg Q)
    have hR_nn : 0 ≤ (nu : ℝ) * matInfNorm R := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg R)
    positivity
  have hT_mono : (T' : ℝ) * (2 * (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * ↑nx * R_C ^ 2 +
        (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * (↑nx * R_C) ^ 2) * ‖wbar‖ ≤
      ((T' + 1 : ℕ) : ℝ) * (2 * (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * ↑nx * R_C ^ 2 +
        (↑nx * matInfNorm Q + ↑nu * matInfNorm R) * (↑nx * R_C) ^ 2) * ‖wbar‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT'_le_T hC1_nn) hwbar_nn
  rw [hsc_split, hcand_split]
  dsimp only [gain]
  linarith [hstage_sum_diff, hterm_tail_diff, hT_mono]

/-- Explicit Lipschitz perturbation gain mapping an equivalent step-zero tube disturbance bound
to the shifted-candidate cost increment when the state-input constraint polytope lies in the
$\ell_\infty$ ball of radius `R_C` and the uncertain linearization bound is bounded below by
`σ_min > 0`. -/
noncomputable def rmpcPerturbationGain {nx nu : ℕ} (T : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (R_C σ_min : ℝ) : ℝ :=
  ((T : ℝ) * (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
      (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) +
    (2 * (nx * matInfNorm P) * nx * R_C ^ 2 + (nx * matInfNorm P) * (nx * R_C) ^ 2)) * σ_min⁻¹

theorem rmpcPerturbationGain_def {nx nu : ℕ} (T : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (R_C σ_min : ℝ) :
    rmpcPerturbationGain T Q R P R_C σ_min =
      ((T : ℝ) * (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
          (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) +
        (2 * (nx * matInfNorm P) * nx * R_C ^ 2 + (nx * matInfNorm P) * (nx * R_C) ^ 2)) *
        σ_min⁻¹ :=
  rfl

theorem rmpcPerturbationGain_nonneg {nx nu : ℕ} (T : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {R_C σ_min : ℝ}
    (hRC : 0 ≤ R_C) (hσ_min : 0 ≤ σ_min) :
    0 ≤ rmpcPerturbationGain T Q R P R_C σ_min := by
  rw [rmpcPerturbationGain_def]
  have hQ : 0 ≤ (nx : ℝ) * matInfNorm Q := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg Q)
  have hR : 0 ≤ (nu : ℝ) * matInfNorm R := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg R)
  have hP : 0 ≤ (nx : ℝ) * matInfNorm P := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg P)
  have hRC2 : 0 ≤ R_C ^ 2 := pow_nonneg hRC 2
  have hnxRC2 : 0 ≤ ((nx : ℝ) * R_C) ^ 2 := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hRC) 2
  exact mul_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg T) (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg hQ hR)) (Nat.cast_nonneg nx))
        hRC2)
      (mul_nonneg (add_nonneg hQ hR) hnxRC2)))
    (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hP) (Nat.cast_nonneg nx)) hRC2)
      (mul_nonneg hP hnxRC2)))
    (inv_nonneg.mpr hσ_min)

/-- One-step optimal-value dissipation inequality with closed-form perturbation gain
`rmpcPerturbationGain T Q R P R_C σ_min`. -/
theorem optimalValue_step_dissipation_le_rmpcPerturbationGain {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    {R_C σ_min : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hσ_min : 0 < σ_min)
    (hσ_lower : ∀ z v τ, (z, v) ∈ constraintPolytope c b → 0 ≤ τ →
      ∀ i : Fin nx, σ_min ≤ σ z v τ i)
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ}
    (hopt : IsOptimalRMPCCandidate f σ c b cf bf Q R P T xt cand)
    (hwt : wt ∈ unitInfBall nx) :
    optimalValue f σ c b cf bf Q R P T (nonlinearStep f E xt (rmpcFeedbackInput cand) wt) -
      optimalValue f σ c b cf bf Q R P T xt ≤
      -stageCost Q R xt (rmpcFeedbackInput cand) +
        rmpcPerturbationGain T Q R P R_C σ_min *
          (‖stepZeroRemainder f xt cand‖ + matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) := by
  have hRC : 0 ≤ R_C := (norm_nonneg _).trans (hC_bound _ hadm.zero_mem)
  let gain : ℝ :=
    (T : ℝ) * (2 * (nx * matInfNorm Q + nu * matInfNorm R) * nx * R_C ^ 2 +
        (nx * matInfNorm Q + nu * matInfNorm R) * (nx * R_C) ^ 2) +
      (2 * (nx * matInfNorm P) * nx * R_C ^ 2 + (nx * matInfNorm P) * (nx * R_C) ^ 2)
  have hQ_nn : 0 ≤ (nx : ℝ) * matInfNorm Q := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg Q)
  have hR_nn : 0 ≤ (nu : ℝ) * matInfNorm R := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg R)
  have hP_nn : 0 ≤ (nx : ℝ) * matInfNorm P := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg P)
  have hgain_nn : 0 ≤ gain := by dsimp only [gain]; positivity
  obtain ⟨wbar, hwbar_ball, hwbar_eq, hwbar_norm⟩ :=
    exists_wbar_norm_le_and_eq hT hσ hopt.feasible hwt hσ_min hσ_lower
  have hsc_feas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T
      (nonlinearStep f E xt (rmpcFeedbackInput cand) wt)
      (shiftedCandidate f σ (terminalPolytope cf bf) Kf T cand wbar) :=
    hopt.feasible.shiftedCandidate_feasible hT hsys.f_zero hadm ⟨0, hXf.zero_mem⟩ hRPI
      hwbar_ball hwbar_eq
  have hV_next : optimalValue f σ c b cf bf Q R P T
      (nonlinearStep f E xt (rmpcFeedbackInput cand) wt) ≤
      (shiftedCandidate f σ (terminalPolytope cf bf) Kf T cand wbar).cost Q R P T :=
    optimalValue_le_cost hQ hR hP hsc_feas
  have hcost_diff := shiftedCandidate_cost_diff_le hRC hC_bound hT hQ hR hP hRPI hLyap
    hopt.feasible hwbar_ball
  have hwbar_bound : gain * ‖wbar‖ ≤ rmpcPerturbationGain T Q R P R_C σ_min *
      (‖stepZeroRemainder f xt cand‖ + matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) := by
    calc gain * ‖wbar‖
        ≤ gain * (σ_min⁻¹ *
            (‖stepZeroRemainder f xt cand‖ +
              matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖)) :=
          mul_le_mul_of_nonneg_left hwbar_norm hgain_nn
      _ = rmpcPerturbationGain T Q R P R_C σ_min *
            (‖stepZeroRemainder f xt cand‖ +
              matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖) := by
          rw [rmpcPerturbationGain_def]; dsimp only [gain]; ring
  rw [← hopt.cost_eq]
  linarith

/-- Explicit one-step optimal-value dissipation inequality: there exists a constant
$L_{\mathrm{V}} \ge 0$ (independent of $x_t, \mathrm{cand}, w_t$) such that for any optimal RMPC
candidate `cand` at $x_t$ and any disturbance $w_t \in \mathcal{B}^{n_{\mathrm{x}}}$, the
next-state optimal value satisfies
$$V_T^\star(x_{t+1}) - V_T^\star(x_t) \le -\ell(x_t, u_t) +
L_{\mathrm{V}}\,\bigl(\|r_0(x_t, \mathrm{cand})\|_\infty + \|w_t\|_\infty\bigr),$$
where $r_0 = \text{stepZeroRemainder } f\,x_t\,\mathrm{cand}$. -/
theorem optimalValue_step_dissipation_explicit {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T) :
    ∃ L_V : ℝ, 0 ≤ L_V ∧
      ∀ {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ},
        IsOptimalRMPCCandidate f σ c b cf bf Q R P T xt cand →
        wt ∈ unitInfBall nx →
        optimalValue f σ c b cf bf Q R P T
            (nonlinearStep f E xt (rmpcFeedbackInput cand) wt) -
          optimalValue f σ c b cf bf Q R P T xt ≤
          -stageCost Q R xt (rmpcFeedbackInput cand) +
            L_V * (‖stepZeroRemainder f xt cand‖ + ‖wt‖) := by
  obtain ⟨σ_min, hσ_min, hσ_lower⟩ := exists_pos_le_sigma hsys hadm hσ
  obtain ⟨R_C, hRC, hC_bound⟩ := hadm.exists_norm_bound
  obtain ⟨M_E, _, hE_bound⟩ := hsys.exists_matInfNorm_E_le hadm.isCompact
  have hgain_nn : 0 ≤ rmpcPerturbationGain T Q R P R_C σ_min :=
    rmpcPerturbationGain_nonneg T Q R P hRC hσ_min.le
  let L_V : ℝ := rmpcPerturbationGain T Q R P R_C σ_min * max 1 M_E
  refine ⟨L_V, mul_nonneg hgain_nn (zero_le_one.trans (le_max_left 1 M_E)),
    fun {xt cand wt} hopt hwt ↦ ?_⟩
  have hdiss := optimalValue_step_dissipation_le_rmpcPerturbationGain Q R P hC_bound hσ_min
    hσ_lower hsys hadm hXf hσ hRPI hLyap hQ hR hP hT hopt hwt
  have hE_xt : matInfNorm (E (xt, rmpcFeedbackInput cand)) ≤ max 1 M_E :=
    (hE_bound _ (hopt.feasible.toLiteral.state_rmpcFeedbackInput_mem hT)).trans (le_max_right 1 M_E)
  have h1_le : (1 : ℝ) ≤ max 1 M_E := le_max_left 1 M_E
  have hrhs_le : ‖stepZeroRemainder f xt cand‖ +
        matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖ ≤
      max 1 M_E * (‖stepZeroRemainder f xt cand‖ + ‖wt‖) := by
    have h_a : ‖stepZeroRemainder f xt cand‖ ≤ max 1 M_E * ‖stepZeroRemainder f xt cand‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h1_le
    have h_b : matInfNorm (E (xt, rmpcFeedbackInput cand)) * ‖wt‖ ≤ max 1 M_E * ‖wt‖ :=
      mul_le_mul_of_nonneg_right hE_xt (norm_nonneg _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hrhs_le hgain_nn
  dsimp only [L_V]
  linarith

/-- Coercive one-step optimal-value dissipation inequality with explicit quadratic state-norm
decay $-c_3 \|x_t\|_\infty^2$: when $Q \succ 0$ and $R, P \succeq 0$, there exist $c_3 > 0$ and
$L_{\mathrm{V}} \ge 0$ such that
$$V_T^\star(x_{t+1}) - V_T^\star(x_t) \le -c_3 \|x_t\|_\infty^2 +
L_{\mathrm{V}}\,\bigl(\|r_0(x_t, \mathrm{cand})\|_\infty + \|w_t\|_\infty\bigr).$$ -/
theorem exists_optimalValue_step_dissipation {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T) :
    ∃ (c₃ L_V : ℝ), 0 < c₃ ∧ 0 ≤ L_V ∧
      ∀ {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ},
        IsOptimalRMPCCandidate f σ c b cf bf Q R P T xt cand →
        wt ∈ unitInfBall nx →
        optimalValue f σ c b cf bf Q R P T
            (nonlinearStep f E xt (rmpcFeedbackInput cand) wt) -
          optimalValue f σ c b cf bf Q R P T xt ≤
          -c₃ * ‖xt‖ ^ 2 + L_V * (‖stepZeroRemainder f xt cand‖ + ‖wt‖) := by
  obtain ⟨c₃, hc₃, hstage_low⟩ := exists_pos_mul_norm_sq_le_stageCost hQ hR
  obtain ⟨L_V, hLV, hdiss⟩ := optimalValue_step_dissipation_explicit Q R P
    hsys hadm hXf hσ hRPI hLyap hQ.posSemidef hR hP hT
  refine ⟨c₃, L_V, hc₃, hLV, fun {xt cand wt} hopt hwt ↦ ?_⟩
  have h1 := hdiss hopt hwt
  have h2 := hstage_low xt (rmpcFeedbackInput cand)
  linarith

end Dissipation

/-! ## §IV-B Regional Input-to-State Stability (Theorem 2) -/

section RegionalISS

/-- **Regional ISS under dominated step-zero linearization remainder**: if the constraint polytope
lies in the $\ell_\infty$ ball of radius `R_C`, $\sigma$ is bounded below by `σ_min > 0`, and along
an optimal RMPC selector `sel` the weighted step-zero remainder satisfies
`rmpcPerturbationGain T Q R P R_C σ_min * ‖stepZeroRemainder f x (sel x)‖ ≤ θ * (x ⬝ᵥ (Q *ᵥ x))`
for some `θ < 1`, then `optimalValue` is a regional discrete-time ISS-Lyapunov function on
`feasibleRegion` and the closed-loop uncertain system is regionally ISS. -/
theorem iss_of_stepZeroRemainder_bound {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsOptimalRMPCCandidate f σ c b cf bf Q R P T x (sel x))
    {R_C σ_min θ : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hσ_min : 0 < σ_min)
    (hσ_lower : ∀ z v τ, (z, v) ∈ constraintPolytope c b → 0 ≤ τ →
      ∀ i : Fin nx, σ_min ≤ σ z v τ i)
    (hθ : θ < 1)
    (hrem : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      rmpcPerturbationGain T Q R P R_C σ_min * ‖stepZeroRemainder f x (sel x)‖ ≤
        θ * (x ⬝ᵥ (Q *ᵥ x))) :
    Dynamics.IsDiscreteISSLyapunovOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) (optimalValue f σ c b cf bf Q R P T) ∧
    Dynamics.IsDiscreteISSOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) ∧
    ∀ x₀ ∈ feasibleRegion f σ c b cf bf T,
      Filter.Tendsto
        (Dynamics.discreteDisturbanceTraj
          (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x₀ 0)
        Filter.atTop (nhds 0) := by
  obtain ⟨c₁, hc₁, hlow⟩ :=
    exists_pos_mul_norm_sq_le_optimalValue (f := f) (σ := σ) (c := c) (b := b) (cf := cf)
      (bf := bf) hQ hR hP hT
  obtain ⟨c₂, hc₂, hhigh⟩ :=
    exists_global_quad_upper_bound_optimalValue (Q := Q) (R := R) (P := P) T hsys hadm hXf
      hQ.posSemidef hR hP hRPI hLyap
  obtain ⟨c_Q, hc_Q, hQ_low⟩ := exists_pos_mul_norm_sq_le_terminalCost hQ
  obtain ⟨M_E, hME, hE_bound⟩ := hsys.exists_matInfNorm_E_le hadm.isCompact
  have hRC : 0 ≤ R_C := (norm_nonneg _).trans (hC_bound _ hadm.zero_mem)
  have hgain_nn : 0 ≤ rmpcPerturbationGain T Q R P R_C σ_min :=
    rmpcPerturbationGain_nonneg T Q R P hRC hσ_min.le
  have hinv : Dynamics.IsRobustPositiveInvariantSet
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      Set.univ (unitInfBall nx) (feasibleRegion f σ c b cf bf T) :=
    isRobustPositiveInvariantSet_feasibleRegion hsys hadm hXf hσ hRPI hT
      fun x hx ↦ (hsel x hx).feasible
  let c₃ : ℝ := (1 - θ) * c_Q
  have hc₃ : 0 < c₃ := mul_pos (sub_pos.mpr hθ) hc_Q
  let c_w : ℝ := rmpcPerturbationGain T Q R P R_C σ_min * M_E
  have hcw : 0 ≤ c_w := mul_nonneg hgain_nn hME
  have hstep : ∀ x ∈ feasibleRegion f σ c b cf bf T, ∀ w ∈ unitInfBall nx,
      optimalValue f σ c b cf bf Q R P T (nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) -
        optimalValue f σ c b cf bf Q R P T x ≤ -c₃ * ‖x‖ ^ 2 + c_w * ‖w‖ := by
    intro x hx w hw
    have hdiss := optimalValue_step_dissipation_le_rmpcPerturbationGain Q R P hC_bound hσ_min
      hσ_lower hsys hadm hXf hσ hRPI hLyap hQ.posSemidef hR hP hT (hsel x hx) hw
    have hstage : x ⬝ᵥ (Q *ᵥ x) ≤ stageCost Q R x (rmpcFeedbackInput (sel x)) :=
      stateQuadForm_le_stageCost hR x (rmpcFeedbackInput (sel x))
    have hrem_x := hrem x hx
    have hQx_low : c_Q * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
      simpa only [terminalCost_def] using hQ_low x
    have hdecay : (1 - θ) * c_Q * ‖x‖ ^ 2 ≤ (1 - θ) * (x ⬝ᵥ (Q *ᵥ x)) := by
      have h1θ : 0 ≤ 1 - θ := (sub_pos.mpr hθ).le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hQx_low h1θ
    have hE_x : matInfNorm (E (x, rmpcFeedbackInput (sel x))) ≤ M_E :=
      hE_bound _ ((hsel x hx).feasible.toLiteral.state_rmpcFeedbackInput_mem hT)
    have hw_term : rmpcPerturbationGain T Q R P R_C σ_min *
        (matInfNorm (E (x, rmpcFeedbackInput (sel x))) * ‖w‖) ≤ c_w * ‖w‖ := by
      calc rmpcPerturbationGain T Q R P R_C σ_min *
            (matInfNorm (E (x, rmpcFeedbackInput (sel x))) * ‖w‖)
          ≤ rmpcPerturbationGain T Q R P R_C σ_min * (M_E * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE_x (norm_nonneg w)) hgain_nn
        _ = c_w * ‖w‖ := by dsimp only [c_w]; ring
    dsimp only [c₃]
    linarith
  have hlyap := PaperLib.Dynamics.isDiscreteISSLyapunovOn_of_pow_bounds two_ne_zero hinv hc₁ hc₂
    hc₃ hcw hlow hhigh hstep
  have hiss := Dynamics.isDiscreteISSOn_of_lyapunov hlyap
  refine ⟨hlyap, hiss, fun x₀ hx₀ ↦
    PaperLib.Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance hiss
      (zero_mem_unitInfBall nx) hx₀⟩

/-- **Regional ISS under vanishing step-zero remainder**: when $r_0(x, \mathrm{sel}(x)) = 0$ on
`feasibleRegion`, regional discrete-time ISS holds without any auxiliary domination constant. -/
theorem iss_of_zero_stepZeroRemainder {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsOptimalRMPCCandidate f σ c b cf bf Q R P T x (sel x))
    (hrem0 : ∀ x ∈ feasibleRegion f σ c b cf bf T, stepZeroRemainder f x (sel x) = 0) :
    Dynamics.IsDiscreteISSLyapunovOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) (optimalValue f σ c b cf bf Q R P T) ∧
    Dynamics.IsDiscreteISSOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) ∧
    ∀ x₀ ∈ feasibleRegion f σ c b cf bf T,
      Filter.Tendsto
        (Dynamics.discreteDisturbanceTraj
          (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x₀ 0)
        Filter.atTop (nhds 0) := by
  obtain ⟨R_C, _, hC_bound⟩ := hadm.exists_norm_bound
  obtain ⟨σ_min, hσ_min, hσ_lower⟩ := exists_pos_le_sigma hsys hadm hσ
  exact iss_of_stepZeroRemainder_bound Q R P hsys hadm hXf hσ hRPI hLyap hQ hR hP hT hsel
    hC_bound hσ_min hσ_lower (θ := 0) zero_lt_one fun x hx ↦ by simp [hrem0 x hx]

/-- **Regional ISS for nominal-anchored RMPC selectors** (`(sel x).z 0 = x` and
`(sel x).ψu 0 = 0`, matching classical tube/anchored MPC where the first nominal state equals the
measured state): `stepZeroRemainder` vanishes automatically and regional ISS holds unconditionally.
-/
theorem iss_of_anchored_stepZero {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsOptimalRMPCCandidate f σ c b cf bf Q R P T x (sel x))
    (hz0 : ∀ x ∈ feasibleRegion f σ c b cf bf T, (sel x).z 0 = x)
    (hψu0 : ∀ x ∈ feasibleRegion f σ c b cf bf T, (sel x).ψu 0 = 0) :
    Dynamics.IsDiscreteISSLyapunovOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) (optimalValue f σ c b cf bf Q R P T) ∧
    Dynamics.IsDiscreteISSOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) ∧
    ∀ x₀ ∈ feasibleRegion f σ c b cf bf T,
      Filter.Tendsto
        (Dynamics.discreteDisturbanceTraj
          (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x₀ 0)
        Filter.atTop (nhds 0) :=
  iss_of_zero_stepZeroRemainder Q R P hsys hadm hXf hσ hRPI hLyap hQ hR hP hT hsel
    fun x hx ↦ stepZeroRemainder_eq_zero_of_z0_eq f (hz0 x hx)
      (hsel x hx).feasible.toLiteral.ψx_zero (hψu0 x hx)

/-- **Unconditional regional ISS for linear nominal dynamics** $f(x, u) = A x + B u$ under any
optimal RMPC selector `sel`, without requiring $z_0^\star = x_t$. -/
theorem iss_of_linear_dynamics {nx nu nc nf : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hE_cont : Continuous E) (hE_unit : ∀ x u, IsUnit (E (x, u)).det)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) E
      (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P
      (closedLoopTerminalMat (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) σ c b cf bf T,
      IsOptimalRMPCCandidate (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) σ c b cf bf Q R P T x (sel x)) :
    let f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ) := fun p ↦ A *ᵥ p.1 + B *ᵥ p.2
    Dynamics.IsDiscreteISSLyapunovOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) (optimalValue f σ c b cf bf Q R P T) ∧
    Dynamics.IsDiscreteISSOn
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      (feasibleRegion f σ c b cf bf T) (unitInfBall nx) ∧
    ∀ x₀ ∈ feasibleRegion f σ c b cf bf T,
      Filter.Tendsto
        (Dynamics.discreteDisturbanceTraj
          (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x₀ 0)
        Filter.atTop (nhds 0) := by
  let f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ) := fun p ↦ A *ᵥ p.1 + B *ᵥ p.2
  have hsys : IsWellPosedSystem f E :=
    ⟨(linearStepCLM A B).contDiff, by simp [f], hE_cont, hE_unit⟩
  exact iss_of_zero_stepZeroRemainder Q R P hsys hadm hXf hσ hRPI hLyap hQ hR hP hT hsel
    fun x hx ↦ stepZeroRemainder_eq_zero_of_linear A B (hsel x hx).feasible.toLiteral.ψx_zero

/-- Existence of an optimal RMPC feedback selector establishing regional discrete-time ISS for
linear nominal dynamics $f(x, u) = A x + B u$ with continuous $\sigma$ monotone in $\tau \ge 0$,
combining `exists_isOptimalRMPCCandidate` and `iss_of_linear_dynamics`. -/
theorem exists_optimal_selector_iss_of_linear_dynamics {nx nu nc nf : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hE_cont : Continuous E) (hE_unit : ∀ x u, IsUnit (E (x, u)).det)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) E
      (constraintPolytope c b) σ)
    (hσ_cont : Continuous (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) × ℝ ↦ σ q.1 q.2.1 q.2.2))
    (hσ_mono : ∀ z v, (z, v) ∈ constraintPolytope c b → MonotoneOn (σ z v) (Set.Ici 0))
    (hRPI : IsTerminalRPISet (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P
      (closedLoopTerminalMat (fun p ↦ A *ᵥ p.1 + B *ᵥ p.2) Kf) Kf)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T) :
    ∃ sel : (Fin nx → ℝ) → RMPCCandidate nx nu,
      let f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ) := fun p ↦ A *ᵥ p.1 + B *ᵥ p.2
      (∀ x ∈ feasibleRegion f σ c b cf bf T,
        IsOptimalRMPCCandidate f σ c b cf bf Q R P T x (sel x)) ∧
      Dynamics.IsDiscreteISSLyapunovOn
        (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
        (feasibleRegion f σ c b cf bf T) (unitInfBall nx) (optimalValue f σ c b cf bf Q R P T) ∧
      Dynamics.IsDiscreteISSOn
        (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
        (feasibleRegion f σ c b cf bf T) (unitInfBall nx) ∧
      ∀ x₀ ∈ feasibleRegion f σ c b cf bf T,
        Filter.Tendsto
          (Dynamics.discreteDisturbanceTraj
            (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x₀ 0)
          Filter.atTop (nhds 0) := by
  classical
  let f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ) := fun p ↦ A *ᵥ p.1 + B *ᵥ p.2
  have hsys : IsWellPosedSystem f E :=
    ⟨(linearStepCLM A B).contDiff, by simp [f], hE_cont, hE_unit⟩
  let defaultCand : RMPCCandidate nx nu :=
    { z := 0, v := 0, ψx := 0, ψu := 0, Φx := 0, Φu := 0, τ := 0 }
  have hex : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      ∃ cand : RMPCCandidate nx nu, IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand :=
    fun x hx ↦ exists_isOptimalRMPCCandidate Q R P hsys hadm hσ hRPI hσ_cont hσ_mono hx
  let sel : (Fin nx → ℝ) → RMPCCandidate nx nu :=
    fun x ↦ if hx : x ∈ feasibleRegion f σ c b cf bf T then (hex x hx).choose else defaultCand
  have hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsOptimalRMPCCandidate f σ c b cf bf Q R P T x (sel x) := by
    intro x hx; simp only [sel, hx, ↓reduceDIte]; exact (hex x hx).choose_spec
  exact ⟨sel, hsel, iss_of_linear_dynamics A B Q R P hE_cont hE_unit hadm hXf hσ hRPI hLyap
    hQ hR hP hT hsel⟩

end RegionalISS

/-! ## Counterexample to Zero-Remainder at $w_t = 0$ in the Proof of Theorem 2 -/

section ErratumCounterexample

private noncomputable def issErrF (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 4 : ℝ) * (p.1 0) ^ 2 + p.2 0

private noncomputable def issErrE (_ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 4 : ℝ)

private def issErrC : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

private def issErrB : Fin 4 → ℝ := fun _ ↦ -1

private def issErrCf : Fin 2 → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ -1

private noncomputable def issErrBf : Fin 2 → ℝ := fun _ ↦ -(1 / 2 : ℝ)

private noncomputable def issErrSigma (_ _ : Fin 1 → ℝ) (τ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ)

private def issErrQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def issErrR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def issErrP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
private def issErrKf : Matrix (Fin 1) (Fin 1) ℝ := 0

private lemma mem_issErrC_iff (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ constraintPolytope issErrC issErrB ↔ |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
  rw [mem_constraintPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [issErrC, issErrB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩ i
    rw [abs_le] at h1 h2
    fin_cases i <;> simp [issErrC, issErrB, dotProduct, Fintype.sum_sum_type] <;> linarith

private lemma mem_issErrXf_iff (x : Fin 1 → ℝ) :
    x ∈ terminalPolytope issErrCf issErrBf ↔ |x 0| ≤ (1 / 2 : ℝ) := by
  rw [mem_terminalPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [issErrCf, issErrBf, dotProduct, Fin.sum_univ_one] at h0 h1
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · intro h i; rw [abs_le] at h; fin_cases i <;> simp [issErrCf, issErrBf, dotProduct] <;> linarith

private lemma issErrF_fderiv (z v dx du : Fin 1 → ℝ) :
    fderiv ℝ issErrF (z, v) (dx, du) = fun _ ↦ (1 / 2 : ℝ) * z 0 * dx 0 + du 0 := by
  let pX : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let pU : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let L : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ((1 / 2 : ℝ) * z 0) • pX + pU
  have hhas : HasFDerivAt issErrF L (z, v) := by
    rw [hasFDerivAt_pi]; intro _
    have hx0 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) pX (z, v) := pX.hasFDerivAt
    have hu0 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) pU (z, v) := pU.hasFDerivAt
    have hsq : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0 * p.1 0)
        (z 0 • pX + z 0 • pX) (z, v) := hx0.mul hx0
    have hmul := (hsq.const_mul (1 / 4 : ℝ)).add hu0
    have hpow : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ issErrF p 0) =
        fun p ↦ (1 / 4 : ℝ) * (p.1 0 * p.1 0) + p.2 0 := by
      ext p; simp only [issErrF]; ring
    change HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ issErrF p 0) _ (z, v)
    rw [hpow]
    convert hmul using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hhas.fderiv]; ext _; simp [L, pX, pU, smul_eq_mul]

private noncomputable def issErrCand (x0 : ℝ) : RMPCCandidate 1 1 where
  z := 0
  v := 0
  ψx := fun k _ ↦ if k = 0 then x0 else 0
  ψu := 0
  Φx := fun k j ↦ if k = 1 ∧ j = 0 then Matrix.diagonal (issErrSigma 0 0 |x0|) else 0
  Φu := 0
  τ := fun _ ↦ |x0|

private lemma issErr_diag_posDef {d : Fin 1 → ℝ} (hd : 0 < d 0) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; simp
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h)
    simp only [star_trivial, mulVec_diagonal, dotProduct, Fin.sum_univ_one]
    nlinarith [mul_self_pos.mpr hx0, hd]

private lemma issErr_diag_posSemidef {d : Fin 1 → ℝ} (hd : 0 ≤ d 0) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; simp
  · simp only [star_trivial, mulVec_diagonal, dotProduct, Fin.sum_univ_one]
    nlinarith [mul_self_nonneg (x 0), hd]

private lemma issErr_standing :
    IsWellPosedSystem issErrF issErrE ∧
    IsAdmissibleConstraintSet issErrC issErrB ∧
    IsOriginInteriorTerminalSet issErrCf issErrBf ∧
    IsUncertainLinearizationBound issErrF issErrE
      (constraintPolytope issErrC issErrB) issErrSigma ∧
    IsTerminalRPISet issErrF issErrSigma issErrC issErrB
      (terminalPolytope issErrCf issErrBf) issErrKf ∧
    IsTerminalLyapunovDecrease issErrQ issErrR issErrP
      (closedLoopTerminalMat issErrF issErrKf) issErrKf := by
  have hwell : IsWellPosedSystem issErrF issErrE := by
    refine ⟨?_, by ext _; simp [issErrF], continuous_const, fun _ _ ↦ ?_⟩
    · refine contDiff_pi.mpr fun _ ↦ ?_
      have hx0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
      have hu0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
      exact (contDiff_const.mul (hx0.pow 2)).add hu0
    · simp only [issErrE, Matrix.det_fin_one, Matrix.of_apply]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hadm : IsAdmissibleConstraintSet issErrC issErrB := by
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope issErrC issErrB = Metric.closedBall (0, 0) 1 := by
        ext p
        rw [mem_issErrC_iff, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        simp [Real.norm_eq_abs]
      rw [hEq]; exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]; intro _; norm_num [issErrB]
  have hXf_int : IsOriginInteriorTerminalSet issErrCf issErrBf := by
    rw [isOriginInteriorTerminalSet_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [mem_issErrXf_iff]
    have hnorm : ‖x‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    exact h0.trans hnorm.le
  have hσ : IsUncertainLinearizationBound issErrF issErrE
      (constraintPolytope issErrC issErrB) issErrSigma := by
    rw [isUncertainLinearizationBound_def]
    intro x u z v w τ _ _ hw hτ i
    have hltv : ltvStep issErrF z v (x - z) (u - v) =
        fun _ ↦ (1 / 2 : ℝ) * z 0 * (x 0 - z 0) + (u 0 - v 0) := by
      rw [ltvStep_eq_fderiv, issErrF_fderiv]; rfl
    have hdiff : (issErrF (z, v) + ltvStep issErrF z v (x - z) (u - v) -
        nonlinearStep issErrF issErrE x u w) i =
        -(1 / 4 : ℝ) * (x 0 - z 0) ^ 2 - (1 / 4 : ℝ) * w 0 := by
      rw [hltv, Pi.sub_apply, Pi.add_apply, nonlinearStep_apply]
      simp only [issErrF, issErrE, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one]
      ring
    rw [vecAbs_apply, hdiff]
    have hx_le : |x 0 - z 0| ≤ τ := by
      have h1 : |x 0 - z 0| ≤ ‖x - z‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - z) 0
      exact h1.trans ((le_max_left ‖x - z‖ ‖u - v‖).trans hτ)
    have hsq : (x 0 - z 0) ^ 2 ≤ τ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 0 - z 0)) hx_le 2
    have hw0 : |w 0| ≤ 1 := mem_unitInfBall_iff.mp hw 0
    calc |-(1 / 4 : ℝ) * (x 0 - z 0) ^ 2 - (1 / 4 : ℝ) * w 0|
        ≤ |-(1 / 4 : ℝ) * (x 0 - z 0) ^ 2| + |(1 / 4 : ℝ) * w 0| := abs_sub _ _
      _ = (1 / 4 : ℝ) * (x 0 - z 0) ^ 2 + (1 / 4 : ℝ) * |w 0| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _),
            abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
            (mul_le_mul_of_nonneg_left hw0 (by norm_num))
      _ = issErrSigma z v τ i := by simp [issErrSigma]
  have hAcl0 : closedLoopTerminalMat issErrF issErrKf = 0 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, closedLoopTerminalMat_def,
      terminalStateJac_def, terminalInputJac_def]
    simp only [Matrix.add_apply, stateJacobian_apply, issErrKf, Matrix.mul_zero,
      Matrix.zero_apply, add_zero]
    have hA := congrFun (issErrF_fderiv 0 0 (Pi.single 0 1) 0) 0
    simp only [Pi.zero_apply] at hA
    rw [hA]; ring
  have hrpi : IsTerminalRPISet issErrF issErrSigma issErrC issErrB
      (terminalPolytope issErrCf issErrBf) issErrKf := by
    rw [isTerminalRPISet_def]
    constructor
    · intro x _ d hd
      rw [mem_issErrXf_iff, hAcl0, Matrix.zero_mulVec, zero_add, terminalSigma_def]
      have hrad_bdd : ∀ y ∈ terminalPolytope issErrCf issErrBf,
          ‖(y, issErrKf *ᵥ y)‖ ≤ (1 / 2 : ℝ) := by
        intro y hy; have hy0 : |y 0| ≤ (1 / 2 : ℝ) := (mem_issErrXf_iff y).mp hy
        rw [Prod.norm_def, max_le_iff]
        refine ⟨?_, by simp [issErrKf]⟩
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]; exact hy0
      have hrad_le : terminalRadius (terminalPolytope issErrCf issErrBf) issErrKf ≤
          (1 / 2 : ℝ) := by
        rw [terminalRadius_def]
        refine csSup_le ⟨‖((0 : Fin 1 → ℝ), issErrKf *ᵥ 0)‖, ⟨0, hXf_int.zero_mem, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy
      have hrad_nn : 0 ≤ terminalRadius (terminalPolytope issErrCf issErrBf) issErrKf := by
        rw [terminalRadius_def]
        refine le_csSup ⟨1 / 2, ?_⟩ ⟨0, hXf_int.zero_mem, by simp⟩
        rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy
      have hrad_sq :
          (terminalRadius (terminalPolytope issErrCf issErrBf) issErrKf) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hrad_nn hrad_le 2
      have hd0 : |d 0| ≤ 1 := mem_unitInfBall_iff.mp hd 0
      simp only [mulVec_diagonal, issErrSigma]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith
    · intro x hx _ _; rw [mem_issErrC_iff]
      exact ⟨((mem_issErrXf_iff x).mp hx).trans (by norm_num), by simp [issErrKf]⟩
  have hlyap : IsTerminalLyapunovDecrease issErrQ issErrR issErrP
      (closedLoopTerminalMat issErrF issErrKf) issErrKf := by
    rw [isTerminalLyapunovDecrease_def, hAcl0]
    have hMat : issErrP - (0ᵀ * issErrP * 0 + issErrQ + issErrKfᵀ * issErrR * issErrKf) =
        Matrix.diagonal fun _ ↦ (1 : ℝ) := by
      ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      simp [issErrP, issErrQ, issErrKf]; norm_num
    rw [hMat]
    exact issErr_diag_posSemidef (by norm_num)
  exact ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩

private lemma issErrCand_half_optimal
    (hadm : IsAdmissibleConstraintSet issErrC issErrB) :
    IsOptimalRMPCCandidate issErrF issErrSigma issErrC issErrB
      issErrCf issErrBf issErrQ issErrR issErrP 1
      (fun _ ↦ (1 / 2 : ℝ)) (issErrCand (1 / 2 : ℝ)) := by
  let xt : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let cand : RMPCCandidate 1 1 := issErrCand (1 / 2 : ℝ)
  have hQ : issErrQ.PosDef := issErr_diag_posDef (by norm_num [issErrQ])
  have hR : issErrR.PosDef := issErr_diag_posDef (by norm_num [issErrR])
  have hP : issErrP.PosDef := issErr_diag_posDef (by norm_num [issErrP])
  have hfeas : IsAnchoredNominalRMPCFeasible issErrF issErrSigma issErrC issErrB
      issErrCf issErrBf 1 xt cand := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ hadm.zero_mem⟩
    · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      ext _; simp [cand, issErrCand, issErrF]
    · ext _; simp [cand, issErrCand, xt]
    · rfl
    · intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
      ext r c; rw [Fin.fin_one_eq_zero r, Fin.fin_one_eq_zero c]
      simp [cand, issErrCand, issErrSigma]
    · intro j _ k hjk hk; omega
    · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      ext _; rw [ltvStep_eq_fderiv, issErrF_fderiv]; simp [cand, issErrCand]
    · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      rw [← forall_mem_constraintPolytope_iff_tightened]; intro p hp
      rw [mem_jointTube_iff] at hp; rcases hp with ⟨_, _, hp1, hp2⟩
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hp1 hp2
      rw [mem_issErrC_iff, hp1, hp2]; simp [cand, issErrCand]; norm_num
    · rw [← forall_mem_terminalPolytope_iff_tightened]; intro y hy
      rw [mem_stateTube_iff] at hy; rcases hy with ⟨d, hd, rfl⟩
      rw [mem_issErrXf_iff]
      have hd0 : |d 0 0| ≤ 1 := mem_unitInfBall_iff.mp (hd 0 zero_lt_one) 0
      have hterm_eq : (0 + cand.ψx 1 + ∑ j ∈ Finset.range 1, cand.Φx 1 j *ᵥ d j) 0 =
          ((1 / 4 : ℝ) * |(1 / 2 : ℝ)| ^ 2 + (1 / 4 : ℝ)) * d 0 0 := by
        simp only [cand, issErrCand, Finset.range_one, Finset.sum_singleton, ↓reduceIte,
          zero_add, Pi.add_apply, Nat.one_ne_zero, and_self, mulVec_diagonal, issErrSigma]
      rw [hterm_eq, abs_mul, abs_of_nonneg (by positivity)]
      have hval : (1 / 4 : ℝ) * |(1 / 2 : ℝ)| ^ 2 + (1 / 4 : ℝ) = (5 / 16 : ℝ) := by norm_num
      rw [hval]; nlinarith
    · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      rw [concatTubeInfNorm_zero, Prod.norm_def, max_le_iff]
      refine ⟨?_, by simp [cand, issErrCand]⟩
      rw [pi_norm_le_iff_of_nonneg (by simp [cand, issErrCand])]
      intro i; rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]; simp [cand, issErrCand]
  refine isOptimalRMPCCandidate_of_le hfeas fun cand' hfeas' ↦ ?_
  have hcost_cand : cand.cost issErrQ issErrR issErrP 1 = (1 / 4 : ℝ) := by
    simp [RMPCCandidate.cost_def, rmpcCost_def, stageCost_def, terminalCost_def,
      cand, issErrCand, issErrQ, issErrR, issErrP, dotProduct, mulVec]
    norm_num
  have hqx := optimalValue_ge_stateQuadForm hQ.posSemidef hR.posSemidef hP.posSemidef
    zero_lt_one (mem_feasibleRegion_iff.mpr ⟨cand', hfeas'⟩)
  have hquad_xt : xt ⬝ᵥ (issErrQ *ᵥ xt) = (1 / 4 : ℝ) := by
    simp [xt, issErrQ, dotProduct, mulVec]; norm_num
  rw [hcost_cand, ← hquad_xt]
  exact hqx.trans (optimalValue_le_cost hQ.posSemidef hR.posSemidef hP.posSemidef hfeas')

/-- Witness showing that even for an optimal RMPC candidate at $x_t \neq 0$ under a genuine
well-posed $C^2$ system satisfying all standing assumptions (`IsWellPosedSystem`,
`IsAdmissibleConstraintSet`, `IsOriginInteriorTerminalSet`, `IsUncertainLinearizationBound`,
`IsTerminalRPISet`, `IsTerminalLyapunovDecrease`, and $Q, R, P \succ 0$), the unanchored nominal
point $z_0^\star = 0 \neq x_t$ produces a strictly positive step-zero linearization mismatch
`stepZeroRemainder f xt cand ≠ 0` and strictly positive $\bar{w} \neq 0$ at $w_t = 0$. -/
theorem erratum_stepZeroRemainder_nonzero_at_optimal_candidate :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ)
      (cf : Fin 2 → Fin 1 → ℝ) (bf : Fin 2 → ℝ)
      (Q R P Kf : Matrix (Fin 1) (Fin 1) ℝ)
      (xt : Fin 1 → ℝ) (cand : RMPCCandidate 1 1),
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsOriginInteriorTerminalSet cf bf ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧
      IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf ∧
      IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf ∧
      IsOptimalRMPCCandidate f σ c b cf bf Q R P 1 xt cand ∧
      stepZeroRemainder f xt cand ≠ 0 ∧
      (∀ wbar : Fin 1 → ℝ,
        cand.Φx 1 0 *ᵥ wbar =
          nonlinearStep f E xt (rmpcFeedbackInput cand) 0 - cand.z 1 - cand.ψx 1 →
        wbar ≠ 0) := by
  let xt : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let cand : RMPCCandidate 1 1 := issErrCand (1 / 2 : ℝ)
  obtain ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩ := issErr_standing
  have hQ : issErrQ.PosDef := issErr_diag_posDef (by norm_num [issErrQ])
  have hR : issErrR.PosDef := issErr_diag_posDef (by norm_num [issErrR])
  have hP : issErrP.PosDef := issErr_diag_posDef (by norm_num [issErrP])
  have hopt : IsOptimalRMPCCandidate issErrF issErrSigma issErrC issErrB
      issErrCf issErrBf issErrQ issErrR issErrP 1 xt cand := issErrCand_half_optimal hadm
  have hrem_ne : stepZeroRemainder issErrF xt cand ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    have hltv : ltvStep issErrF (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0) = 0 := by
      rw [ltvStep_eq_fderiv, issErrF_fderiv]; ext _; simp [cand, issErrCand]
    rw [stepZeroRemainder_def, Pi.sub_apply, Pi.add_apply, hltv] at h0
    simp only [cand, issErrCand, rmpcFeedbackInput_def, issErrF, xt, Pi.zero_apply,
      add_zero] at h0
    norm_num at h0
  have hwbar_ne : ∀ wbar : Fin 1 → ℝ,
      cand.Φx 1 0 *ᵥ wbar =
        nonlinearStep issErrF issErrE xt (rmpcFeedbackInput cand) 0 - cand.z 1 - cand.ψx 1 →
      wbar ≠ 0 := by
    intro wbar hwbar hw0
    subst hw0
    rw [Matrix.mulVec_zero, nonlinearStep_zero_disturbance] at hwbar
    have h0 := congr_fun hwbar 0
    simp only [Pi.zero_apply, Pi.sub_apply, cand, issErrCand, issErrF, rmpcFeedbackInput_def,
      xt, add_zero] at h0
    norm_num at h0
  exact ⟨issErrF, issErrE, issErrSigma, issErrC, issErrB, issErrCf, issErrBf,
    issErrQ, issErrR, issErrP, issErrKf, xt, cand,
    hwell, hadm, hXf_int, hQ, hR, hP, hσ, hrpi, hlyap, hopt, hrem_ne, hwbar_ne⟩

end ErratumCounterexample

end Papers.arxiv_2509_18760
