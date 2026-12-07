module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abinash Nayak, "Interpretation of
   Plug-and-Play (PnP) algorithms from a different angle", arXiv:2106.07795,
   https://arxiv.org/abs/2106.07795. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2106_07795.StructuredDescent

/-!
# Forward–Backward Splitting Plug-and-Play, Denoiser Tuning, and Fast FBS-PnP

Formalizes the remaining analytical observations of Remark 2.3 (lines 328–331) together with
Section 3 (lines 336–463) of Abinash Nayak,
*Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0).

## Main declarations

* **Remark 2.3 supplements — Step-perturbation equivalence and unstopped noisy limits**:
  `Papers.arxiv_2106_07795.tendsto_step_perturbation_iff_tendsto_iterFromSteps_sub`,
  `Papers.arxiv_2106_07795.tendsto_norm_sub_of_tendsto_ne`,
  `Papers.arxiv_2106_07795.unstopped_noisy_lsDiscrepancy_nonregularization`,
  `Papers.arxiv_2106_07795.unstopped_noisy_lsDiscrepancy_of_mem_range`.
* **Section 3.1 — Forward–backward splitting PnP (`FBS-PnP`), descent, and Landweber bounds**:
  `Papers.arxiv_2106_07795.fbsPnpDataStep`,
  `Papers.arxiv_2106_07795.fbsPnpDataStep_lsGrad_eq_landweberGradStep`,
  `Papers.arxiv_2106_07795.fbsPnpStep`,
  `Papers.arxiv_2106_07795.fbsPnpStep_proximalMap_eq_proxGradStep`,
  `Papers.arxiv_2106_07795.fbsPnpIter`,
  `Papers.arxiv_2106_07795.fbsPnpIter_proximalMap_eq_proxGradIter`,
  `Papers.arxiv_2106_07795.fbsPnpScaledIter`, `Papers.arxiv_2106_07795.fbsPnpHalfIter`,
  `Papers.arxiv_2106_07795.fbsPnpDir`,
  `Papers.arxiv_2106_07795.fbsPnpDir_eq_proxStepDir`,
  `Papers.arxiv_2106_07795.fbsPnpDir_eq_add`,
  `Papers.arxiv_2106_07795.fbsPnpIter_eq_iterFromSteps`,
  `Papers.arxiv_2106_07795.inner_fbsPnpDir_ge`,
  `Papers.arxiv_2106_07795.isDescentDir_fbsPnpDir_of_norm_lt`,
  `Papers.arxiv_2106_07795.fbsPnpIter_mem_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.exists_isDescentDir_fbsPnpDir_and_not_norm_lt`,
  `Papers.arxiv_2106_07795.erratum3_fbsPnp_prev_x_norm_counterexample`,
  `Papers.arxiv_2106_07795.fbsPnpHalfIter_zero_eq_landweberConstIter_one`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_one_sub_landweberConstIter_one`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_succ_sub_landweberConstIter_succ_le`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_sub_landweberConstIter_le_add_sum`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_sub_landweberConstIter_le`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_sub_landweberConstIter_le_asc`,
  `Papers.arxiv_2106_07795.norm_fbsPnpIter_sub_landweberConstIter_le_of_mul_sq_le_one`.
* **Section 3.1.1 — Reinforcing weaker denoisers via step-size reduction**:
  `Papers.arxiv_2106_07795.eventually_norm_grad_lt_denoiser_of_continuousAt`,
  `Papers.arxiv_2106_07795.exists_smaller_step_eq_denoising_ratio`.
* **Section 3.1.2 — Attenuating stronger denoisers and criterion-selected tuning**:
  `Papers.arxiv_2106_07795.relaxedDenoise`,
  `Papers.arxiv_2106_07795.relaxedDenoise_eq_affine`,
  `Papers.arxiv_2106_07795.norm_relaxedDenoise_sub`,
  `Papers.arxiv_2106_07795.relaxedFbsPnpDir`,
  `Papers.arxiv_2106_07795.relaxedFbsPnpDir_eq_fbsPnpDir`,
  `Papers.arxiv_2106_07795.relaxedFbsPnpDir_eq_add`,
  `Papers.arxiv_2106_07795.attenuationRatio`,
  `Papers.arxiv_2106_07795.attenuationRatio_lt_one`,
  `Papers.arxiv_2106_07795.gammaAttenuation`,
  `Papers.arxiv_2106_07795.norm_relaxedFbsPnpDir_gammaAttenuation_sub`,
  `Papers.arxiv_2106_07795.inner_relaxedFbsPnpDir_ge`,
  `Papers.arxiv_2106_07795.inner_relaxedFbsPnpDir_nonneg_of_le`,
  `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_of_lt`,
  `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_gammaAttenuation`,
  `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_at_ratio_iff`,
  `Papers.arxiv_2106_07795.erratum4_attenuation_boundary_counterexample`,
  `Papers.arxiv_2106_07795.exists_isMinOn_relaxedDenoise_Icc`,
  `Papers.arxiv_2106_07795.exists_isMinOn_denoiserStrength_Icc`,
  `Papers.arxiv_2106_07795.exists_not_convexOn_relaxedDenoise`,
  `Papers.arxiv_2106_07795.exists_no_isMinOn_relaxedDenoise_Ioc`,
  `Papers.arxiv_2106_07795.exists_isMinOn_relaxedDenoise_Ioc_not_isDescentDir`,
  `Papers.arxiv_2106_07795.exists_not_convexOn_denoiserStrength`.
* **Section 3.2 — Fast FBS-PnP (`FISTA-PnP`)**:
  `Papers.arxiv_2106_07795.fistaMomentum`,
  `Papers.arxiv_2106_07795.fistaMomentum_nesterovWeight_zero`,
  `Papers.arxiv_2106_07795.fistaMomentum_nesterovWeight_nonneg`,
  `Papers.arxiv_2106_07795.fistaMomentum_nesterovWeight_lt_one`,
  `Papers.arxiv_2106_07795.fastFbsPnpIter`,
  `Papers.arxiv_2106_07795.fastFbsPnpIter_one_eq_fbsPnpIter_one`,
  `Papers.arxiv_2106_07795.fastFbsPnpIter_succ_sub_eq`,
  `Papers.arxiv_2106_07795.isDescentDir_fastFbsPnpIter_sub_iff`,
  `Papers.arxiv_2106_07795.fastFbsPnpIter_mem_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.fistaPnpState`,
  `Papers.arxiv_2106_07795.fistaPnpState_proximalMap_eq_fistaState`.

## Source correspondence

* Remark 2.3 (lines 328–331).
* Section 3.1, Eqs. (3.1)–(3.5) (lines 339–380).
* Section 3.1.1 (lines 382–386).
* Section 3.1.2, Eqs. (3.6)–(3.11) (lines 412–450).
* Section 3.2, Eq. (3.12) (lines 452–463).

## Formalization Notes

Two statement discrepancies in Section 3.1 of `arXiv:2106.07795v1` are documented with
explicit counterexamples on `EuclideanSpace ℝ (Fin 2)` using firmly nonexpansive denoisers and sharp
repaired theorems:
1. Equation `(3.4)` (line 354) writes `‖H_{σ_k}(x_k^δ) - x_k^δ‖ <
   ‖-τ ∇_x D(x_{k-1}^δ)‖` with `x_{k-1}^δ` on the right-hand side, whereas the derivation on
   line 358 evaluates the gradient at `z_{k-1}^δ`. With `x_{k-1}^δ` literally, `(3.4)` can hold
   strictly at `k = 1` and `k = 2` while `d_1^δ = z_2^δ - z_1^δ = 0` fails `IsDescentDir`
   (`Papers.arxiv_2106_07795.erratum3_fbsPnp_prev_x_norm_counterexample`, repaired by
   `Papers.arxiv_2106_07795.isDescentDir_fbsPnpDir_of_norm_lt`).
2. Line 422 writes the non-strict attenuation bound `α ≤ ‖-τ ∇_x D(z_{k-1}^δ)‖ /
   ‖H_{σ_k}(x_k^δ) - x_k^δ‖ < 1` (and `γ ≤ 1` on line 429) for strict descent `(2.6)`. At the
   upper boundary `α = attenuationRatio` (`γ = 1`), an opposing firmly nonexpansive denoiser gives
   `d_k^δ(α) = 0`, violating strict descent
   (`Papers.arxiv_2106_07795.erratum4_attenuation_boundary_counterexample`, repaired by
   `Papers.arxiv_2106_07795.inner_relaxedFbsPnpDir_nonneg_of_le`,
   `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_of_lt`,
   `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_gammaAttenuation`, and
   `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_at_ratio_iff`).
3. Equation `(3.9)` (line 432) minimizes over `(0, 1]`, where a
   global minimizer need not exist (`Papers.arxiv_2106_07795.exists_no_isMinOn_relaxedDenoise_Ioc`,
   as remarked on line 436); compactifying to `Set.Icc 0 1` guarantees attainment for continuous
   criteria (`Papers.arxiv_2106_07795.exists_isMinOn_relaxedDenoise_Icc`).
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Step-Perturbation Equivalence and Unstopped Noisy Limits -/

section RemarkSupplements

private lemma iterFromSteps_sub_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → E} {x : ℕ → E} {τ : ℝ} (hx : ∀ i, x (i + 1) = x i - τ • g (x i))
    (z₀ : E) (e : ℕ → E) (j : ℕ) :
    iterFromSteps z₀ e j - x j = (z₀ - x 0) + ∑ i ∈ Finset.range j, (e i + τ • g (x i)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterFromSteps_succ, hx j, Finset.sum_range_succ, ← add_assoc, ← ih]; abel

private lemma tendsto_sum_range_nhds_zero {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {f : ℕ → α → E} {j : ℕ} (hf : ∀ i < j, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun δ ↦ ∑ i ∈ Finset.range j, f i δ) l (nhds 0) := by
  induction j with
  | zero => simp [tendsto_const_nhds]
  | succ j ih =>
    have hprev := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hlast := hf j (Nat.lt_succ_self j)
    simpa only [Finset.sum_range_succ, add_zero] using hprev.add hlast

/-- Equivalence between step-perturbation convergence `e_fam δ i + τ δ • g_fam δ (x_fam δ i) → 0`
for all `i < k` and iterate-proximity convergence `iterFromSteps (z₀ δ) (e_fam δ) j - x_fam δ j → 0`
for all `j ≤ k` whenever `z₀ δ - x_fam δ 0 → 0`. -/
theorem tendsto_step_perturbation_iff_tendsto_iterFromSteps_sub {α E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {l : Filter α}
    {g_fam : α → E → E} {x_fam : α → ℕ → E} {z₀ : α → E} {e_fam : α → ℕ → E} {τ : α → ℝ}
    (hx : ∀ᶠ δ in l, ∀ i, x_fam δ (i + 1) = x_fam δ i - τ δ • g_fam δ (x_fam δ i))
    (h0 : Tendsto (fun δ ↦ z₀ δ - x_fam δ 0) l (nhds 0)) (k : ℕ) :
    (∀ i < k, Tendsto (fun δ ↦ e_fam δ i + τ δ • g_fam δ (x_fam δ i)) l (nhds 0)) ↔
      ∀ j ≤ k, Tendsto (fun δ ↦ iterFromSteps (z₀ δ) (e_fam δ) j - x_fam δ j) l (nhds 0) := by
  refine ⟨fun he j hj ↦ ?_, fun hzx i hi ↦ ?_⟩
  · have hs := tendsto_sum_range_nhds_zero (f := fun i δ ↦ e_fam δ i + τ δ • g_fam δ (x_fam δ i))
      fun i hi ↦ he i (lt_of_lt_of_le hi hj)
    have hsum : Tendsto
        (fun δ ↦ (z₀ δ - x_fam δ 0) + ∑ i ∈ Finset.range j, (e_fam δ i + τ δ • g_fam δ (x_fam δ i)))
        l (nhds 0) := by simpa only [add_zero] using h0.add hs
    refine hsum.congr' ?_
    filter_upwards [hx] with δ hxδ
    exact (iterFromSteps_sub_eq_sum hxδ (z₀ δ) (e_fam δ) j).symm
  · have hdiff : Tendsto
        (fun δ ↦ (iterFromSteps (z₀ δ) (e_fam δ) (i + 1) - x_fam δ (i + 1)) -
          (iterFromSteps (z₀ δ) (e_fam δ) i - x_fam δ i)) l (nhds 0) := by
      simpa only [sub_self] using (hzx (i + 1) (Nat.succ_le_of_lt hi)).sub (hzx i hi.le)
    refine hdiff.congr' ?_
    filter_upwards [hx] with δ hxδ
    rw [iterFromSteps_succ, hxδ i]; abel

/-- Along any non-trivial filter `l`, convergence `z → x_lim` to a limit `x_lim ≠ x_hat` forces the
recovery error `‖z k - x_hat‖` to converge to the strictly positive limit `‖x_lim - x_hat‖` and
precludes convergence to `x_hat`. -/
theorem tendsto_norm_sub_of_tendsto_ne {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    [l.NeBot] {z : α → E} {x_lim x_hat : E} (hz : Tendsto z l (nhds x_lim))
    (hne : x_lim ≠ x_hat) :
    0 < ‖x_lim - x_hat‖ ∧
      Tendsto (fun k ↦ ‖z k - x_hat‖) l (nhds ‖x_lim - x_hat‖) ∧
      ¬ Tendsto z l (nhds x_hat) :=
  ⟨norm_sub_pos_iff.mpr hne, (hz.sub_const x_hat).norm, fun h ↦ hne (tendsto_nhds_unique hz h)⟩

/-- Any unstopped sequence `z : ℕ → H₁` converging to a global minimizer `x_dag_δ` of the noisy
least-squares discrepancy `lsDiscrepancy A b_δ` fails to recover the exact solution `x_hat`
(`A x_hat = b`) whenever `A.adjoint b_δ ≠ A.adjoint b`. -/
theorem unstopped_noisy_lsDiscrepancy_nonregularization {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) {b_δ b : H₂} {x_dag_δ x_hat : H₁} {z : ℕ → H₁}
    (hmin : IsMinOn (lsDiscrepancy A b_δ) Set.univ x_dag_δ)
    (hx_hat : A x_hat = b) (hnoise : A.adjoint b_δ ≠ A.adjoint b)
    (hz : Tendsto z atTop (nhds x_dag_δ)) :
    x_dag_δ ≠ x_hat ∧ 0 < ‖x_dag_δ - x_hat‖ ∧
      Tendsto (fun k ↦ ‖z k - x_hat‖) atTop (nhds ‖x_dag_δ - x_hat‖) ∧
      ¬ Tendsto z atTop (nhds x_hat) := by
  have hnorm_eq := (isMinOn_lsDiscrepancy_univ_iff A b_δ x_dag_δ).mp hmin
  have hne : x_dag_δ ≠ x_hat := fun heq ↦ hnoise (by rw [← hnorm_eq, heq, hx_hat])
  exact ⟨hne, tendsto_norm_sub_of_tendsto_ne hz hne⟩

/-- When the noisy datum `b_δ` lies in `Set.range A` and `b_δ ≠ b`, any global minimizer `x_dag_δ`
of `lsDiscrepancy A b_δ` satisfies `A x_dag_δ = b_δ` and any sequence `z` converging to `x_dag_δ`
has strictly positive asymptotic recovery error against every exact solution `A x_hat = b`. -/
theorem unstopped_noisy_lsDiscrepancy_of_mem_range {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {b_δ b : H₂} {x_dag_δ x_hat : H₁} {z : ℕ → H₁}
    (hmin : IsMinOn (lsDiscrepancy A b_δ) Set.univ x_dag_δ)
    (hx_hat : A x_hat = b) (hb_range : b_δ ∈ Set.range A) (hnoise : b_δ ≠ b)
    (hz : Tendsto z atTop (nhds x_dag_δ)) :
    A x_dag_δ = b_δ ∧ x_dag_δ ≠ x_hat ∧ 0 < ‖x_dag_δ - x_hat‖ ∧
      Tendsto (fun k ↦ ‖z k - x_hat‖) atTop (nhds ‖x_dag_δ - x_hat‖) ∧
      ¬ Tendsto z atTop (nhds x_hat) := by
  rcases hb_range with ⟨w, hw⟩
  have hle : lsDiscrepancy A b_δ x_dag_δ ≤ 0 := by
    simpa only [(lsDiscrepancy_eq_zero_iff A b_δ w).mpr hw] using isMinOn_univ_iff.mp hmin w
  have hAx : A x_dag_δ = b_δ :=
    (lsDiscrepancy_eq_zero_iff A b_δ x_dag_δ).mp
      (le_antisymm hle (lsDiscrepancy_nonneg A b_δ x_dag_δ))
  have hne : x_dag_δ ≠ x_hat := fun heq ↦ hnoise (by rw [← hAx, heq, hx_hat])
  exact ⟨hAx, hne, tendsto_norm_sub_of_tendsto_ne hz hne⟩

end RemarkSupplements

/-! ### 2. Forward–Backward Splitting PnP (`FBS-PnP`) Operators, Iterates, and Directions -/

section FbsPnpDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Data-consistency (forward gradient) step `z ↦ z - τ • g z` of FBS-PnP. -/
@[nolint defsWithUnderscore]
def fbsPnpDataStep (g : E → E) (τ : ℝ) (z : E) : E := z - τ • g z
theorem fbsPnpDataStep_def (g : E → E) (τ : ℝ) :
    fbsPnpDataStep g τ = fun z ↦ z - τ • g z := by rfl
@[simp, grind =] theorem fbsPnpDataStep_apply (g : E → E) (τ : ℝ) (z : E) :
    fbsPnpDataStep g τ z = z - τ • g z := by rfl

/-- One forward–backward splitting Plug-and-Play step `z ↦ H (z - τ • g z)` composing the
data-consistency step with a general denoiser `H : E → E`. -/
@[nolint defsWithUnderscore]
def fbsPnpStep (g H : E → E) (τ : ℝ) (z : E) : E := H (z - τ • g z)
theorem fbsPnpStep_def (g H : E → E) (τ : ℝ) :
    fbsPnpStep g H τ = fun z ↦ H (z - τ • g z) := by rfl
@[simp, grind =] theorem fbsPnpStep_apply (g H : E → E) (τ : ℝ) (z : E) :
    fbsPnpStep g H τ z = H (z - τ • g z) := by rfl

/-- Factorization `fbsPnpStep g H τ z = H (fbsPnpDataStep g τ z)`. -/
theorem fbsPnpStep_eq_apply_fbsPnpDataStep (g H : E → E) (τ : ℝ) (z : E) :
    fbsPnpStep g H τ z = H (fbsPnpDataStep g τ z) := by rfl

/-- Variable-step, variable-denoiser FBS-PnP iterate sequence `z_k` starting from `z₀`. -/
@[nolint defsWithUnderscore]
def fbsPnpIter (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => fbsPnpStep g (H k) (τ k) (fbsPnpIter g H τ z₀ k)
theorem fbsPnpIter_def (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fbsPnpIter g H τ z₀ k =
      Nat.casesOn k z₀ (fun m ↦ fbsPnpStep g (H m) (τ m) (fbsPnpIter g H τ z₀ m)) := by
  cases k <;> rfl
@[simp, grind =] theorem fbsPnpIter_zero (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) :
    fbsPnpIter g H τ z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem fbsPnpIter_succ (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fbsPnpIter g H τ z₀ (k + 1) = fbsPnpStep g (H k) (τ k) (fbsPnpIter g H τ z₀ k) := by rfl

/-- FBS-PnP iteration driven by a noise-level-indexed denoiser family `H_fam : ℝ → E → E` with
coupled denoising strength `σ_k = τ k * σ` at step `k`. -/
@[nolint defsWithUnderscore]
def fbsPnpScaledIter (g : E → E) (H_fam : ℝ → E → E) (σ : ℝ) (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) : E :=
  fbsPnpIter g (fun m ↦ H_fam (τ m * σ)) τ z₀ k
theorem fbsPnpScaledIter_def (g : E → E) (H_fam : ℝ → E → E) (σ : ℝ) (τ : ℕ → ℝ) (z₀ : E) :
    fbsPnpScaledIter g H_fam σ τ z₀ = fbsPnpIter g (fun m ↦ H_fam (τ m * σ)) τ z₀ := by rfl
@[simp, grind =] theorem fbsPnpScaledIter_zero (g : E → E) (H_fam : ℝ → E → E) (σ : ℝ)
    (τ : ℕ → ℝ) (z₀ : E) : fbsPnpScaledIter g H_fam σ τ z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem fbsPnpScaledIter_succ (g : E → E) (H_fam : ℝ → E → E) (σ : ℝ)
    (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fbsPnpScaledIter g H_fam σ τ z₀ (k + 1) =
      fbsPnpStep g (H_fam (τ k * σ)) (τ k) (fbsPnpScaledIter g H_fam σ τ z₀ k) := by rfl

/-- Intermediate data-consistency iterate `x_{k+1}^δ = z_k^δ - τ_k • g z_k^δ` (0-indexed at `k`). -/
@[nolint defsWithUnderscore]
def fbsPnpHalfIter (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) : E :=
  fbsPnpDataStep g (τ k) (fbsPnpIter g H τ z₀ k)
theorem fbsPnpHalfIter_def (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) :
    fbsPnpHalfIter g H τ z₀ = fun k ↦ fbsPnpDataStep g (τ k) (fbsPnpIter g H τ z₀ k) := by rfl
@[simp, grind =] theorem fbsPnpHalfIter_apply (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E)
    (k : ℕ) : fbsPnpHalfIter g H τ z₀ k = fbsPnpDataStep g (τ k) (fbsPnpIter g H τ z₀ k) := by rfl

/-- Denoising step relation `fbsPnpIter g H τ z₀ (k + 1) = H k (fbsPnpHalfIter g H τ z₀ k)`. -/
theorem fbsPnpIter_succ_eq_apply_fbsPnpHalfIter (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E)
    (k : ℕ) : fbsPnpIter g H τ z₀ (k + 1) = H k (fbsPnpHalfIter g H τ z₀ k) := by rfl

/-- Effective structure-imposing step direction `fbsPnpStep g H τ z - z` of FBS-PnP at `z`. -/
@[nolint defsWithUnderscore]
def fbsPnpDir (g H : E → E) (τ : ℝ) (z : E) : E := fbsPnpStep g H τ z - z
theorem fbsPnpDir_def (g H : E → E) (τ : ℝ) : fbsPnpDir g H τ = fun z ↦ fbsPnpStep g H τ z - z := by
  rfl
@[simp, grind =] theorem fbsPnpDir_apply (g H : E → E) (τ : ℝ) (z : E) :
    fbsPnpDir g H τ z = fbsPnpStep g H τ z - z := by rfl

/-- Identification of `fbsPnpDir` with `proxStepDir` for an arbitrary operator `H`. -/
theorem fbsPnpDir_eq_proxStepDir (g H : E → E) (τ : ℝ) (z : E) :
    fbsPnpDir g H τ z = proxStepDir g H τ z := by
  rw [fbsPnpDir_apply, fbsPnpStep_apply, proxStepDir_apply]

/-- Decomposition of `fbsPnpDir` into the data-consistency displacement `-τ • g z` plus the
data-denoising displacement `H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z`. -/
theorem fbsPnpDir_eq_add (g H : E → E) (τ : ℝ) (z : E) :
    fbsPnpDir g H τ z = (-τ • g z) + (H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z) := by
  rw [fbsPnpDir_apply, fbsPnpStep_apply, fbsPnpDataStep_apply, neg_smul]; abel

/-- Representation of `fbsPnpIter` via `iterFromSteps` driven by `fbsPnpDir`. -/
theorem fbsPnpIter_eq_iterFromSteps (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fbsPnpIter g H τ z₀ k =
      iterFromSteps z₀ (fun i ↦ fbsPnpDir g (H i) (τ i) (fbsPnpIter g H τ z₀ i)) k := by
  induction k with
  | zero => rw [fbsPnpIter_zero, iterFromSteps_zero]
  | succ k ih => rw [fbsPnpIter_succ, iterFromSteps_succ, ← ih, fbsPnpDir_apply, add_sub_cancel]

end FbsPnpDefs

section FbsPnpBridgesAndDescent

/-- For the scaled least-squares gradient `lsGrad A b`, `fbsPnpDataStep` coincides with
`landweberGradStep`. -/
theorem fbsPnpDataStep_lsGrad_eq_landweberGradStep {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (z : H₁) :
    fbsPnpDataStep (lsGrad A b) τ z = landweberGradStep A b τ z := by
  rw [fbsPnpDataStep_apply, landweberGradStep_apply]

/-- When the denoiser is `TauCeti.proximalMap ψ γ`, `fbsPnpStep` coincides with
`TauCeti.proxGradStep`. -/
theorem fbsPnpStep_proximalMap_eq_proxGradStep {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (z : H) :
    fbsPnpStep g (TauCeti.proximalMap ψ γ) (γ : ℝ) z = TauCeti.proxGradStep g ψ γ z := by
  rw [fbsPnpStep_apply, TauCeti.proxGradStep_def]

/-- Constant-step FBS-PnP with `TauCeti.proximalMap ψ γ` coincides at every iterate with
`TauCeti.proxGradIter`. -/
theorem fbsPnpIter_proximalMap_eq_proxGradIter {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (z₀ : H) (k : ℕ) :
    fbsPnpIter g (fun _ ↦ TauCeti.proximalMap ψ γ) (fun _ ↦ (γ : ℝ)) z₀ k =
      TauCeti.proxGradIter g ψ γ z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fbsPnpIter_succ, ih, fbsPnpStep_proximalMap_eq_proxGradStep, TauCeti.proxGradIter_succ]

section InnerDescent

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Cauchy–Schwarz inner-product lower bound for `fbsPnpDir` against `-τ • g z` (`0 ≤ τ`). -/
theorem inner_fbsPnpDir_ge (g H : H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) (z : H₁) :
    τ * ‖g z‖ * (τ * ‖g z‖ - ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖) ≤
      ⟪fbsPnpDir g H τ z, -τ • g z⟫_ℝ := by
  rw [fbsPnpDir_eq_proxStepDir, fbsPnpDataStep_apply]
  exact inner_proxStepDir_ge g H hτ z

/-- Whenever `0 ≤ τ` and the denoising perturbation norm at `fbsPnpDataStep g τ z` is strictly
smaller than the data-consistency step norm `‖-τ • g z‖`, `fbsPnpDir g H τ z` is a strict descent
direction relative to `g` at `z`. -/
theorem isDescentDir_fbsPnpDir_of_norm_lt (g H : H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) {z : H₁}
    (hnorm : ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ < ‖-τ • g z‖) :
    0 < τ ∧ g z ≠ 0 ∧ 0 < ⟪fbsPnpDir g H τ z, -τ • g z⟫_ℝ ∧
      IsDescentDir g z (fbsPnpDir g H τ z) := by
  rw [fbsPnpDataStep_apply] at hnorm; rw [fbsPnpDir_eq_proxStepDir]
  exact isDescentDir_proxStepDir_of_norm_lt g H hτ hnorm

/-- If at every step `i < k` (`1 ≤ k`, `(k : ℕ∞) ≤ kMax`) the denoising perturbation is strictly
smaller in norm than `‖-(τ i) • g (fbsPnpIter g H τ z₀ i)‖` with `0 ≤ τ i`, then `fbsPnpIter`
belongs to the structured iterative regularization family `structuredFamilyI3`. -/
theorem fbsPnpIter_mem_structuredFamilyI3 (g : H₁ → H₁) (H : ℕ → H₁ → H₁) {τ : ℕ → ℝ}
    {z₀ : H₁} {k : ℕ} {kMax : ℕ∞} (hk1 : 1 ≤ k) (hkMax : (k : ℕ∞) ≤ kMax)
    (hτ : ∀ i < k, 0 ≤ τ i)
    (hnorm : ∀ i < k,
      ‖H i (fbsPnpHalfIter g H τ z₀ i) - fbsPnpHalfIter g H τ z₀ i‖ <
        ‖-(τ i) • g (fbsPnpIter g H τ z₀ i)‖) :
    fbsPnpIter g H τ z₀ k ∈ structuredFamilyI3 g z₀ kMax := by
  let d : ℕ → H₁ := fun i ↦ fbsPnpDir g (H i) (τ i) (fbsPnpIter g H τ z₀ i)
  have hiter := fun m ↦ fbsPnpIter_eq_iterFromSteps g H τ z₀ m
  refine mem_structuredFamilyI3_iff.mpr ⟨d, k, hk1, hkMax, fun i hi ↦ ?_, hiter k⟩
  rw [← hiter i]
  exact (isDescentDir_fbsPnpDir_of_norm_lt g (H i) (hτ i hi) (hnorm i hi)).2.2.2

end InnerDescent

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma opNorm_id_finTwo :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine le_antisymm ContinuousLinearMap.norm_id_le ?_
  have h1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_finTwo]; norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  simpa only [ContinuousLinearMap.id_apply, h1, mul_one] using
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).le_opNorm !₂[1, 0]

private lemma lsGrad_id_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b w : H) :
    lsGrad (ContinuousLinearMap.id ℝ H) b w = w - b := by
  rw [lsGrad_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

private lemma isFirmlyNonexpansive_constFirst (c : ℝ) :
    IsFirmlyNonexpansive (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[c, u 1]) := by
  rw [isFirmlyNonexpansive_iff]; intro u v
  rw [norm_sq_finTwo, norm_sq_finTwo, norm_sq_finTwo]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
  linarith

private lemma isFirmlyNonexpansive_smul_add {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    IsFirmlyNonexpansive (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u + w) := by
  rw [isFirmlyNonexpansive_iff]; intro u v
  have h1 : (c • u + w) - (c • v + w) = c • (u - v) := by module
  have h2 : (u - (c • u + w)) - (v - (c • v + w)) = (1 - c) • (u - v) := by module
  have hcoef : c ^ 2 + (1 - c) ^ 2 ≤ 1 := by nlinarith
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hc0,
    Real.norm_of_nonneg (sub_nonneg.mpr hc1), mul_pow, mul_pow]
  nlinarith [sq_nonneg ‖u - v‖]

private lemma continuous_lsDiscrepancy {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) : Continuous (lsDiscrepancy A b) := by
  rw [lsDiscrepancy_def]; exact ((A.continuous.sub continuous_const).norm).pow 2

/-- Sufficiency without necessity for the FBS-PnP norm criterion: on `EuclideanSpace ℝ (Fin 2)`
there exists a firmly nonexpansive denoiser `H` such that `fbsPnpDir` is a strict descent direction
decreasing `lsDiscrepancy` even though `‖H x₁ - x₁‖ > ‖-τ • lsGrad A b_δ z₀‖`. -/
theorem exists_isDescentDir_fbsPnpDir_and_not_norm_lt :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let g := lsGrad A b_δ
      let x₁ := fbsPnpDataStep g τ z₀
      Function.Bijective A ∧ 0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧
      IsFirmlyNonexpansive H ∧ LipschitzWith 1 H ∧
      IsDescentDir g z₀ (fbsPnpDir g H τ z₀) ∧
      lsDiscrepancy A b_δ (fbsPnpStep g H τ z₀) < lsDiscrepancy A b_δ z₀ ∧
      ¬ (‖H x₁ - x₁‖ < ‖-τ • g z₀‖) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (1 / 2 : ℝ) • u + !₂[3, 0]
  have hfirm : IsFirmlyNonexpansive H :=
    isFirmlyNonexpansive_smul_add (by norm_num) (by norm_num) !₂[3, 0]
  refine ⟨b_δ, H, 1 / 4, 0, Function.bijective_id, by norm_num,
    by rw [opNorm_id_finTwo]; norm_num, hfirm, hfirm.lipschitzWith_one, ?_, ?_, ?_⟩
  · rw [isDescentDir_iff, fbsPnpDir_apply, fbsPnpStep_apply, lsGrad_id_apply, inner_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num
  · rw [fbsPnpStep_apply, lsGrad_id_apply, lsDiscrepancy_apply, lsDiscrepancy_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num
  · push Not
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [fbsPnpDataStep_apply, lsGrad_id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num

/-- Counterexample showing that replacing `z_{k-1}^δ` by `x_{k-1}^δ` on the right-hand side of the
FBS-PnP denoising norm bound allows both `k = 1` and `k = 2` to satisfy the literal inequality
strictly for a firmly nonexpansive denoiser while `fbsPnpDir` at `z_1^δ` vanishes and fails
`IsDescentDir`. -/
theorem erratum3_fbsPnp_prev_x_norm_counterexample :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let g := lsGrad A b_δ
      let z₀ : EuclideanSpace ℝ (Fin 2) := 0
      let x₀ : EuclideanSpace ℝ (Fin 2) := 0
      let z := fbsPnpIter g (fun _ ↦ H) (fun _ ↦ τ) z₀
      let x₁ := fbsPnpHalfIter g (fun _ ↦ H) (fun _ ↦ τ) z₀ 0
      let x₂ := fbsPnpHalfIter g (fun _ ↦ H) (fun _ ↦ τ) z₀ 1
      Function.Bijective A ∧ 0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧ b_δ ≠ 0 ∧
      IsFirmlyNonexpansive H ∧ LipschitzWith 1 H ∧
      x₁ = landweberConstIter A b_δ τ x₀ 1 ∧
      ‖H x₁ - x₁‖ < ‖-τ • g x₀‖ ∧
      ‖H x₂ - x₂‖ < ‖-τ • g x₁‖ ∧
      g (z 1) ≠ 0 ∧
      fbsPnpDir g H τ (z 1) = 0 ∧
      ¬ IsDescentDir g (z 1) (fbsPnpDir g H τ (z 1)) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[8 / 3, 0]
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[3 / 2, u 1]
  have hfirm : IsFirmlyNonexpansive H := isFirmlyNonexpansive_constFirst (3 / 2)
  refine ⟨b_δ, H, 3 / 8, ?_⟩; dsimp only
  have hx1 : fbsPnpHalfIter (lsGrad A b_δ) (fun _ ↦ H) (fun _ ↦ 3 / 8) 0 0 = !₂[1, 0] := by
    rw [fbsPnpHalfIter_apply, fbsPnpIter_zero, fbsPnpDataStep_apply, lsGrad_id_apply]
    ext j; fin_cases j <;> simp [b_δ]
  have hz1 : fbsPnpIter (lsGrad A b_δ) (fun _ ↦ H) (fun _ ↦ 3 / 8) 0 1 = !₂[3 / 2, 0] := by
    rw [fbsPnpIter_succ_eq_apply_fbsPnpHalfIter, hx1]; ext j; fin_cases j <;> simp [H]
  have hx2 : fbsPnpHalfIter (lsGrad A b_δ) (fun _ ↦ H) (fun _ ↦ 3 / 8) 0 1 = !₂[31 / 16, 0] := by
    rw [fbsPnpHalfIter_apply, hz1, fbsPnpDataStep_apply, lsGrad_id_apply]
    ext j; (fin_cases j <;> simp [b_δ]); norm_num
  refine ⟨Function.bijective_id, by norm_num, by rw [opNorm_id_finTwo]; norm_num, ?_,
    hfirm, hfirm.lipschitzWith_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b_δ] at this
  · rw [fbsPnpHalfIter_apply, fbsPnpIter_zero, landweberConstIter_succ, landweberConstIter_zero,
      fbsPnpDataStep_lsGrad_eq_landweberGradStep]
  · refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hx1, lsGrad_id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num
  · refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hx1, hx2, lsGrad_id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    norm_num
  · rw [hz1, lsGrad_id_apply]; intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, PiLp.sub_apply, PiLp.zero_apply] at this
    norm_num at this
  · have hstep : fbsPnpStep (lsGrad A b_δ) H (3 / 8)
        (fbsPnpIter (lsGrad A b_δ) (fun _ ↦ H) (fun _ ↦ 3 / 8) 0 1) = !₂[3 / 2, 0] := by
      change H (fbsPnpHalfIter (lsGrad A b_δ) (fun _ ↦ H) (fun _ ↦ 3 / 8) 0 1) = !₂[3 / 2, 0]
      rw [hx2]; ext j; fin_cases j <;> simp [H]
    rw [fbsPnpDir_apply, hstep, hz1, sub_self]
  · rw [isDescentDir_iff, hz1, fbsPnpDir_apply, fbsPnpStep_apply, lsGrad_id_apply, inner_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    norm_num

end FbsPnpBridgesAndDescent

/-! ### 3. Proximity Bounds Between FBS-PnP Iterates and Landweber Iterates -/

section LandweberProximity

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma fbsPnpHalfIter_sub_landweberConstIter_succ (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) (τ : ℝ) (z₀ y₀ : H₁) (m : ℕ) :
    fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m - landweberConstIter A b_δ τ y₀ (m + 1) =
      (fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m - landweberConstIter A b_δ τ y₀ m) -
        τ • A.gramOp
          (fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m - landweberConstIter A b_δ τ y₀ m) := by
  simp only [fbsPnpHalfIter_apply, landweberConstIter_succ, fbsPnpDataStep_apply,
    landweberGradStep_apply, lsGrad_apply, A.gramOp_apply, map_sub, smul_sub]
  abel

/-- From matching initial iterates `z₀ = y₀`, the first FBS-PnP data-consistency iterate coincides
with the first constant-step Landweber iterate. -/
theorem fbsPnpHalfIter_zero_eq_landweberConstIter_one (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) (τ : ℝ) {z₀ y₀ : H₁} (hz₀ : z₀ = y₀) :
    fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ 0 = landweberConstIter A b_δ τ y₀ 1 := by
  subst hz₀
  rw [fbsPnpHalfIter_apply, fbsPnpIter_zero, landweberConstIter_succ, landweberConstIter_zero,
    fbsPnpDataStep_lsGrad_eq_landweberGradStep]

/-- Exact norm identity at `k = 1` when `z₀ = y₀`: `‖z_1^δ - y_1^δ‖ = ‖H_0(x_1^δ) - x_1^δ‖`. -/
theorem norm_fbsPnpIter_one_sub_landweberConstIter_one (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) (τ : ℝ) {z₀ y₀ : H₁} (hz₀ : z₀ = y₀) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ 1 - landweberConstIter A b_δ τ y₀ 1‖ =
      ‖H 0 (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ 0) -
        fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ 0‖ := by
  rw [fbsPnpIter_succ_eq_apply_fbsPnpHalfIter,
    ← fbsPnpHalfIter_zero_eq_landweberConstIter_one A b_δ H τ hz₀]

/-- One-step recursive bound between `fbsPnpIter` and `landweberConstIter` for `0 ≤ τ`. -/
theorem norm_fbsPnpIter_succ_sub_landweberConstIter_succ_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) (z₀ y₀ : H₁) (m : ℕ) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (m + 1) -
        landweberConstIter A b_δ τ y₀ (m + 1)‖ ≤
      ‖H m (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m) -
          fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m‖ +
        (1 + τ * ‖A.gramOp‖) *
          ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m - landweberConstIter A b_δ τ y₀ m‖ := by
  set xNext := fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m
  set diff := fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ m - landweberConstIter A b_δ τ y₀ m
  have hsplit : fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (m + 1) -
      landweberConstIter A b_δ τ y₀ (m + 1) =
      (H m xNext - xNext) + (diff - τ • A.gramOp diff) := by
    rw [fbsPnpIter_succ_eq_apply_fbsPnpHalfIter,
      ← fbsPnpHalfIter_sub_landweberConstIter_succ A b_δ H τ z₀ y₀ m]
    dsimp only [xNext]; abel
  have hlin : ‖diff - τ • A.gramOp diff‖ ≤ (1 + τ * ‖A.gramOp‖) * ‖diff‖ := by
    calc ‖diff - τ • A.gramOp diff‖
        ≤ ‖diff‖ + ‖τ • A.gramOp diff‖ := norm_sub_le _ _
      _ = ‖diff‖ + τ * ‖A.gramOp diff‖ := by rw [norm_smul, Real.norm_of_nonneg hτ]
      _ ≤ ‖diff‖ + τ * (‖A.gramOp‖ * ‖diff‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (A.gramOp.le_opNorm diff) hτ) _
      _ = (1 + τ * ‖A.gramOp‖) * ‖diff‖ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add_right hlin _)

/-- General proximity bound between `fbsPnpIter` from `z₀` and `landweberConstIter` from `y₀` for
`0 ≤ τ`, keeping the initial discrepancy term `(1 + τ * ‖A.gramOp‖) ^ k * ‖z₀ - y₀‖`. -/
theorem norm_fbsPnpIter_sub_landweberConstIter_le_add_sum (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) (z₀ y₀ : H₁) (k : ℕ) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k - landweberConstIter A b_δ τ y₀ k‖ ≤
      (1 + τ * ‖A.gramOp‖) ^ k * ‖z₀ - y₀‖ +
        ∑ i ∈ Finset.range k, (1 + τ * ‖A.gramOp‖) ^ i *
          ‖H (k - 1 - i) (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k - 1 - i)) -
            fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k - 1 - i)‖ := by
  set q : ℝ := 1 + τ * ‖A.gramOp‖
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let δ : ℕ → ℝ := fun j ↦
    ‖H j (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j) -
      fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j‖
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := norm_fbsPnpIter_succ_sub_landweberConstIter_succ_le A b_δ H hτ z₀ y₀ k
    have hmul := mul_le_mul_of_nonneg_left ih hq
    have hsum_eq : ∑ i ∈ Finset.range (k + 1), q ^ i * δ (k - i) =
        δ k + q * ∑ i ∈ Finset.range k, q ^ i * δ (k - 1 - i) := by
      rw [Finset.sum_range_succ' (fun i ↦ q ^ i * δ (k - i)), pow_zero, one_mul, Nat.sub_zero,
        Finset.mul_sum, add_comm]
      refine congrArg (δ k + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [show k - (i + 1) = k - 1 - i by omega, pow_succ']; ring
    simp only [Nat.add_sub_cancel] at hsum_eq ⊢
    change ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k + 1) -
        landweberConstIter A b_δ τ y₀ (k + 1)‖ ≤
      q ^ (k + 1) * ‖z₀ - y₀‖ + ∑ i ∈ Finset.range (k + 1), q ^ i * δ (k - i)
    rw [hsum_eq, pow_succ']; linarith

/-- Proximity bound between `fbsPnpIter` and `landweberConstIter` from matching initial iterates
`z₀ = y₀` (`0 ≤ τ`), indexed in descending denoising step order `i ∈ Finset.range k`. -/
theorem norm_fbsPnpIter_sub_landweberConstIter_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) {z₀ y₀ : H₁} (hz₀ : z₀ = y₀) (k : ℕ) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k - landweberConstIter A b_δ τ y₀ k‖ ≤
      ∑ i ∈ Finset.range k, (1 + τ * ‖A.gramOp‖) ^ i *
        ‖H (k - 1 - i) (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k - 1 - i)) -
          fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k - 1 - i)‖ := by
  simpa only [hz₀, sub_self, norm_zero, mul_zero, zero_add] using
    norm_fbsPnpIter_sub_landweberConstIter_le_add_sum A b_δ H hτ z₀ y₀ k

/-- Ascending-index form of the FBS-PnP-to-Landweber proximity bound (`z₀ = y₀`, `0 ≤ τ`). -/
theorem norm_fbsPnpIter_sub_landweberConstIter_le_asc (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) {z₀ y₀ : H₁} (hz₀ : z₀ = y₀) (k : ℕ) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k - landweberConstIter A b_δ τ y₀ k‖ ≤
      ∑ j ∈ Finset.range k, (1 + τ * ‖A.gramOp‖) ^ (k - 1 - j) *
        ‖H j (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j) -
          fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j‖ := by
  refine (norm_fbsPnpIter_sub_landweberConstIter_le A b_δ H hτ hz₀ k).trans_eq ?_
  let f : ℕ → ℝ := fun j ↦ (1 + τ * ‖A.gramOp‖) ^ (k - 1 - j) *
    ‖H j (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j) -
      fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j‖
  have hrefl : ∑ i ∈ Finset.range k, f (k - 1 - i) = ∑ j ∈ Finset.range k, f j :=
    Finset.sum_range_reflect f k
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hrefl
  have hlt := Finset.mem_range.mp hi
  dsimp only [f]; rw [show k - 1 - (k - 1 - i) = i by omega]

/-- Nonexpansive Landweber proximity bound: in the nonexpansive step-size regime `0 ≤ τ` and
`τ * ‖A‖ ^ 2 ≤ 1`, the Landweber propagation operator is a contraction (`≤ 1`), removing the
exponential `(1 + τ * ‖A.gramOp‖) ^ i` growth factor altogether. -/
theorem norm_fbsPnpIter_sub_landweberConstIter_le_of_mul_sq_le_one (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (H : ℕ → H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) (hτA : τ * ‖A‖ ^ 2 ≤ 1) (z₀ y₀ : H₁) (k : ℕ) :
    ‖fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k - landweberConstIter A b_δ τ y₀ k‖ ≤
      ‖z₀ - y₀‖ + ∑ j ∈ Finset.range k,
        ‖H j (fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j) -
          fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ j‖ := by
  let B : H₁ →L[ℝ] H₂ := Real.sqrt τ • A
  have hB : ‖B‖ ≤ 1 := by
    dsimp only [B]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg τ)]
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    rwa [mul_pow, Real.sq_sqrt hτ, one_pow]
  have herr : ∀ v : H₁, v - τ • A.gramOp v = B.landweberErrorOp v := fun v ↦ by
    rw [B.landweberErrorOp_apply, A.gramOp_apply]
    refine congrArg (v - ·) (ext_inner_right ℝ fun w ↦ ?_)
    rw [B.adjoint_inner_left, real_inner_smul_left, A.adjoint_inner_left]
    dsimp only [B]
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt hτ]
  induction k with
  | zero => simp
  | succ k ih =>
    set xNext := fbsPnpHalfIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k
    set diff := fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ k - landweberConstIter A b_δ τ y₀ k
    have hsplit : fbsPnpIter (lsGrad A b_δ) H (fun _ ↦ τ) z₀ (k + 1) -
        landweberConstIter A b_δ τ y₀ (k + 1) =
        (diff - τ • A.gramOp diff) + (H k xNext - xNext) := by
      rw [fbsPnpIter_succ_eq_apply_fbsPnpHalfIter,
        ← fbsPnpHalfIter_sub_landweberConstIter_succ A b_δ H τ z₀ y₀ k]
      dsimp only [xNext]; abel
    have hcontr : ‖diff - τ • A.gramOp diff‖ ≤ ‖diff‖ := by
      rw [herr diff]
      exact (B.landweberErrorOp.le_opNorm diff).trans
        (mul_le_of_le_one_left (norm_nonneg diff) (B.opNorm_landweberErrorOp_le_one hB))
    rw [hsplit, Finset.sum_range_succ, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add_left (hcontr.trans ih) _)

end LandweberProximity

/-! ### 4. Reinforcing Weaker Denoisers via Step-Size Reduction -/

section ReinforcingWeakDenoisers

/-- For any denoiser `H` continuous at `z` with `H z ≠ z`, reducing the step-size `τ > 0`
sufficiently close to `0` reverses the FBS-PnP descent-norm inequality so that the denoising step
exceeds the data-consistency step in norm. -/
theorem eventually_norm_grad_lt_denoiser_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → E) {H : E → E} {z : E}
    (hcont : ContinuousAt H z) (hz : H z ≠ z) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ‖-τ • g z‖ < ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ := by
  have hdata_cont : Continuous fun τ : ℝ ↦ fbsPnpDataStep g τ z :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : fbsPnpDataStep g 0 z = z := by simp
  have hden : Tendsto (fun τ : ℝ ↦ ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖)
      (𝓝[>] 0) (𝓝 ‖H z - z‖) := by
    have hH0 : ContinuousAt (fun τ : ℝ ↦ H (fbsPnpDataStep g τ z)) 0 :=
      ContinuousAt.comp (h0.symm ▸ hcont) hdata_cont.continuousAt
    have hsub : ContinuousAt (fun τ : ℝ ↦ ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖) 0 :=
      (hH0.sub hdata_cont.continuousAt).norm
    exact (h0 ▸ hsub.tendsto).mono_left nhdsWithin_le_nhds
  have hgrad : Tendsto (fun τ : ℝ ↦ ‖-τ • g z‖) (𝓝[>] 0) (𝓝 0) := by
    have hca : Continuous fun τ : ℝ ↦ ‖-τ • g z‖ :=
      (continuous_id.neg.smul continuous_const).norm
    simpa using (hca.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : 0 < ‖H z - z‖ := norm_sub_pos_iff.mpr hz
  filter_upwards [(tendsto_order.mp hgrad).2 _ (half_pos hpos),
    (tendsto_order.mp hden).1 _ (half_lt_self hpos)] with τ h1 h2
  exact h1.trans h2

/-- Intermediate-value step-size reinforcement: if a continuous denoiser `H` with `H z ≠ z` is weak
at step-size `τ₀ > 0` (`‖H(x_1(τ₀)) - x_1(τ₀)‖ < θ * ‖-τ₀ • g z‖` for a target ratio `θ < 1`),
there exists a strictly smaller positive step-size `τ ∈ (0, τ₀)` attaining the larger relative
denoising ratio `θ` while preserving `IsDescentDir g z (fbsPnpDir g H τ z)`. -/
theorem exists_smaller_step_eq_denoising_ratio {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] (g : H₁ → H₁) {H : H₁ → H₁}
    {z : H₁} {τ₀ θ : ℝ} (hcont : Continuous H) (hz : H z ≠ z) (hτ₀ : 0 < τ₀) (hθ1 : θ < 1)
    (hweak : ‖H (fbsPnpDataStep g τ₀ z) - fbsPnpDataStep g τ₀ z‖ < θ * ‖-τ₀ • g z‖) :
    ∃ τ : ℝ, 0 < τ ∧ τ < τ₀ ∧
      ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ = θ * ‖-τ • g z‖ ∧
      ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ < ‖-τ • g z‖ ∧
      IsDescentDir g z (fbsPnpDir g H τ z) := by
  let φ : ℝ → ℝ := fun τ ↦ ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ - θ * (τ * ‖g z‖)
  have hdata_cont : Continuous fun τ : ℝ ↦ fbsPnpDataStep g τ z :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hφ_cont : Continuous φ :=
    ((hcont.comp hdata_cont).sub hdata_cont).norm.sub
      (continuous_const.mul (continuous_id.mul continuous_const))
  have hφ_0 : 0 < φ 0 := by
    dsimp only [φ]
    rw [fbsPnpDataStep_apply, zero_smul, sub_zero, zero_mul, mul_zero, sub_zero]
    exact norm_sub_pos_iff.mpr hz
  have hφ_τ₀ : φ τ₀ < 0 := by
    dsimp only [φ]
    have hnorm_τ₀ : ‖-τ₀ • g z‖ = τ₀ * ‖g z‖ := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ₀.le]
    rw [hnorm_τ₀] at hweak; linarith
  obtain ⟨τ, ⟨hτ_pos, hτ_lt⟩, hφ_eq⟩ :=
    intermediate_value_Ioo' hτ₀.le hφ_cont.continuousOn ⟨hφ_τ₀, hφ_0⟩
  have hnorm_τ : ‖-τ • g z‖ = τ * ‖g z‖ := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ_pos.le]
  have heq : ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ = θ * ‖-τ • g z‖ := by
    dsimp only [φ] at hφ_eq; rw [hnorm_τ]; linarith
  have hprod_pos : 0 < θ * ‖-τ₀ • g z‖ := (norm_nonneg _).trans_lt hweak
  have hg_pos : 0 < ‖g z‖ := by
    by_contra! hle
    have hg0 : ‖g z‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [neg_smul, norm_neg, norm_smul, hg0, mul_zero, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hv_pos : 0 < ‖-τ • g z‖ := by rw [hnorm_τ]; exact mul_pos hτ_pos hg_pos
  have hlt : ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ < ‖-τ • g z‖ := by
    rw [heq]; nlinarith
  exact ⟨τ, hτ_pos, hτ_lt, heq, hlt,
    (isDescentDir_fbsPnpDir_of_norm_lt g H hτ_pos.le hlt).2.2.2⟩

end ReinforcingWeakDenoisers

/-! ### 5. Attenuating Stronger Denoisers and Criterion-Selected Tuning -/

section AttenuatingStrongDenoisers

section ModuleRelaxed

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relaxed (damped) denoising operator `x ↦ x + α • (H x - x)`. -/
@[nolint defsWithUnderscore]
def relaxedDenoise (H : E → E) (α : ℝ) (x : E) : E := x + α • (H x - x)
theorem relaxedDenoise_def (H : E → E) (α : ℝ) :
    relaxedDenoise H α = fun x ↦ x + α • (H x - x) := by rfl
@[simp, grind =] theorem relaxedDenoise_apply (H : E → E) (α : ℝ) (x : E) :
    relaxedDenoise H α x = x + α • (H x - x) := by rfl

/-- Convex/affine combination form `relaxedDenoise H α x = (1 - α) • x + α • H x`. -/
theorem relaxedDenoise_eq_affine (H : E → E) (α : ℝ) (x : E) :
    relaxedDenoise H α x = (1 - α) • x + α • H x := by
  rw [relaxedDenoise_apply]; module

@[grind =] theorem relaxedDenoise_zero (H : E → E) (x : E) : relaxedDenoise H 0 x = x := by simp
@[grind =] theorem relaxedDenoise_one (H : E → E) (x : E) : relaxedDenoise H 1 x = H x := by simp

/-- Relaxed FBS-PnP step direction `relaxedDenoise H α (fbsPnpDataStep g τ z) - z`. -/
@[nolint defsWithUnderscore]
def relaxedFbsPnpDir (g H : E → E) (τ α : ℝ) (z : E) : E :=
  relaxedDenoise H α (fbsPnpDataStep g τ z) - z
theorem relaxedFbsPnpDir_def (g H : E → E) (τ α : ℝ) :
    relaxedFbsPnpDir g H τ α = fun z ↦ relaxedDenoise H α (fbsPnpDataStep g τ z) - z := by rfl
@[simp, grind =] theorem relaxedFbsPnpDir_apply (g H : E → E) (τ α : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ α z = relaxedDenoise H α (fbsPnpDataStep g τ z) - z := by rfl

/-- Identification `relaxedFbsPnpDir g H τ α z = fbsPnpDir g (relaxedDenoise H α) τ z`. -/
theorem relaxedFbsPnpDir_eq_fbsPnpDir (g H : E → E) (τ α : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ α z = fbsPnpDir g (relaxedDenoise H α) τ z := by rfl

/-- Decomposition of `relaxedFbsPnpDir` into `(fbsPnpDataStep g τ z - z)` plus `α`-scaled denoising
perturbation. -/
theorem relaxedFbsPnpDir_eq_add (g H : E → E) (τ α : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ α z =
      (fbsPnpDataStep g τ z - z) + α • (H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z) := by
  rw [relaxedFbsPnpDir_apply, relaxedDenoise_apply]; abel

/-- Explicit negative-gradient form of `relaxedFbsPnpDir`. -/
theorem relaxedFbsPnpDir_eq_neg_smul_add (g H : E → E) (τ α : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ α z =
      (-τ • g z) + α • (H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z) := by
  rw [relaxedFbsPnpDir_eq_add, fbsPnpDataStep_apply, neg_smul]; abel

@[grind =] theorem relaxedFbsPnpDir_zero (g H : E → E) (τ : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ 0 z = -τ • g z := by
  rw [relaxedFbsPnpDir_eq_neg_smul_add, zero_smul, add_zero]

@[grind =] theorem relaxedFbsPnpDir_one (g H : E → E) (τ : ℝ) (z : E) :
    relaxedFbsPnpDir g H τ 1 z = fbsPnpDir g H τ z := by
  rw [relaxedFbsPnpDir_eq_neg_smul_add, one_smul, fbsPnpDir_eq_add]

end ModuleRelaxed

section SeminormedRelaxed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Denoising perturbation norm scaling `‖relaxedDenoise H α x - x‖ = |α| * ‖H x - x‖`. -/
theorem norm_relaxedDenoise_sub (H : E → E) (α : ℝ) (x : E) :
    ‖relaxedDenoise H α x - x‖ = |α| * ‖H x - x‖ := by
  rw [relaxedDenoise_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- Critical attenuation threshold `‖-τ • g z‖ / ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖`
comparing data-consistency improvement to denoising strength. -/
@[nolint defsWithUnderscore]
noncomputable def attenuationRatio (g H : E → E) (τ : ℝ) (z : E) : ℝ :=
  ‖-τ • g z‖ / ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖
theorem attenuationRatio_def (g H : E → E) (τ : ℝ) :
    attenuationRatio g H τ =
      fun z ↦ ‖-τ • g z‖ / ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ := by rfl
@[simp, grind =] theorem attenuationRatio_apply (g H : E → E) (τ : ℝ) (z : E) :
    attenuationRatio g H τ z =
      ‖-τ • g z‖ / ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ := by rfl

/-- In the strong-denoiser regime `‖-τ • g z‖ < ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖`,
`0 ≤ attenuationRatio g H τ z` and `attenuationRatio g H τ z < 1`. -/
theorem attenuationRatio_lt_one (g H : E → E) (τ : ℝ) {z : E}
    (hstrong : ‖-τ • g z‖ < ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖) :
    0 ≤ attenuationRatio g H τ z ∧ attenuationRatio g H τ z < 1 := by
  have hden_pos : 0 < ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ :=
    (norm_nonneg _).trans_lt hstrong
  rw [attenuationRatio_apply]
  exact ⟨div_nonneg (norm_nonneg _) hden_pos.le, (div_lt_one hden_pos).mpr hstrong⟩

/-- Proximity-parameterized attenuation `γ * attenuationRatio g H τ z`. -/
@[nolint defsWithUnderscore]
noncomputable def gammaAttenuation (g H : E → E) (τ γ : ℝ) (z : E) : ℝ :=
  γ * attenuationRatio g H τ z
theorem gammaAttenuation_def (g H : E → E) (τ γ : ℝ) :
    gammaAttenuation g H τ γ = fun z ↦ γ * attenuationRatio g H τ z := by rfl
@[simp, grind =] theorem gammaAttenuation_apply (g H : E → E) (τ γ : ℝ) (z : E) :
    gammaAttenuation g H τ γ z = γ * attenuationRatio g H τ z := by rfl

end SeminormedRelaxed

/-- When `H (z - τ • g z) ≠ z - τ • g z` and `0 ≤ γ`, the deviation of `relaxedFbsPnpDir` at
`gammaAttenuation g H τ γ z` from the pure gradient step `-τ • g z` has exact norm
`γ * ‖-τ • g z‖`. -/
theorem norm_relaxedFbsPnpDir_gammaAttenuation_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g H : E → E) (τ : ℝ) {γ : ℝ} {z : E}
    (hHx : H (z - τ • g z) ≠ z - τ • g z) (hγ : 0 ≤ γ) :
    ‖relaxedFbsPnpDir g H τ (gammaAttenuation g H τ γ z) z - (-τ • g z)‖ = γ * ‖-τ • g z‖ := by
  have hne : ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ ≠ 0 := by
    rw [fbsPnpDataStep_apply]; exact norm_sub_eq_zero_iff.not.mpr hHx
  have hα_nn : 0 ≤ gammaAttenuation g H τ γ z := by
    rw [gammaAttenuation_apply, attenuationRatio_apply]; positivity
  rw [relaxedFbsPnpDir_eq_neg_smul_add, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hα_nn, gammaAttenuation_apply, attenuationRatio_apply, mul_assoc,
    div_mul_cancel₀ _ hne]

section HilbertRelaxedDescent

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Inner-product lower bound for `relaxedFbsPnpDir` against `-τ • g z` (`0 ≤ τ`, `0 ≤ α`). -/
theorem inner_relaxedFbsPnpDir_ge (g H : H₁ → H₁) {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (z : H₁) :
    τ * ‖g z‖ * (τ * ‖g z‖ - α * ‖H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖) ≤
      ⟪relaxedFbsPnpDir g H τ α z, -τ • g z⟫_ℝ := by
  have h := inner_fbsPnpDir_ge g (relaxedDenoise H α) hτ z
  rwa [← relaxedFbsPnpDir_eq_fbsPnpDir, norm_relaxedDenoise_sub, abs_of_nonneg hα] at h

/-- Non-strict inner-product bound: for `0 ≤ τ` and `0 ≤ α ≤ attenuationRatio g H τ z`,
`0 ≤ ⟪relaxedFbsPnpDir g H τ α z, -τ • g z⟫_ℝ`. -/
theorem inner_relaxedFbsPnpDir_nonneg_of_le (g H : H₁ → H₁) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα0 : 0 ≤ α) {z : H₁} (hα_le : α ≤ attenuationRatio g H τ z) :
    0 ≤ ⟪relaxedFbsPnpDir g H τ α z, -τ • g z⟫_ℝ := by
  set u := H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z
  have hv : ‖-τ • g z‖ = τ * ‖g z‖ := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  have hprod : α * ‖u‖ ≤ τ * ‖g z‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, mul_zero]; positivity
    · rw [attenuationRatio_apply, hv, le_div_iff₀ hu_pos] at hα_le; exact hα_le
  exact (mul_nonneg (mul_nonneg hτ (norm_nonneg _)) (sub_nonneg.mpr hprod)).trans
    (inner_relaxedFbsPnpDir_ge g H hτ hα0 z)

/-- Strict attenuation descent theorem: whenever `0 ≤ τ` and `0 ≤ α < attenuationRatio g H τ z`,
`0 < τ`, `g z ≠ 0`, and `relaxedFbsPnpDir g H τ α z` is a strict descent direction at `z`. -/
theorem isDescentDir_relaxedFbsPnpDir_of_lt (g H : H₁ → H₁) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα0 : 0 ≤ α) {z : H₁} (hα_lt : α < attenuationRatio g H τ z) :
    0 < τ ∧ g z ≠ 0 ∧ 0 < ⟪relaxedFbsPnpDir g H τ α z, -τ • g z⟫_ℝ ∧
      IsDescentDir g z (relaxedFbsPnpDir g H τ α z) := by
  set u := H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z
  have hrat_pos : 0 < attenuationRatio g H τ z := hα0.trans_lt hα_lt
  have hu_pos : 0 < ‖u‖ := by
    by_contra! hle
    have hu0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [attenuationRatio_apply] at hrat_pos
    change 0 < ‖-τ • g z‖ / ‖u‖ at hrat_pos
    rw [hu0, div_zero] at hrat_pos
    exact lt_irrefl 0 hrat_pos
  have hmul_lt : ‖relaxedDenoise H α (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z‖ <
      ‖-τ • g z‖ := by
    rw [norm_relaxedDenoise_sub, abs_of_nonneg hα0]
    exact (lt_div_iff₀ hu_pos).mp hα_lt
  rw [relaxedFbsPnpDir_eq_fbsPnpDir]
  exact isDescentDir_fbsPnpDir_of_norm_lt g (relaxedDenoise H α) hτ hmul_lt

/-- For `0 < τ`, `g z ≠ 0`, and any proximity parameter `0 ≤ γ < 1`,
`relaxedFbsPnpDir g H τ (gammaAttenuation g H τ γ z) z` is a strict descent direction at `z`. -/
theorem isDescentDir_relaxedFbsPnpDir_gammaAttenuation (g H : H₁ → H₁) {τ γ : ℝ} {z : H₁}
    (hτ : 0 < τ) (hg : g z ≠ 0) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsDescentDir g z (relaxedFbsPnpDir g H τ (gammaAttenuation g H τ γ z) z) := by
  by_cases hHx : H (fbsPnpDataStep g τ z) = fbsPnpDataStep g τ z
  · have hrat0 : gammaAttenuation g H τ γ z = 0 := by
      rw [gammaAttenuation_apply, attenuationRatio_apply, hHx, sub_self, norm_zero, div_zero,
        mul_zero]
    rw [hrat0, relaxedFbsPnpDir_zero, isDescentDir_iff, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, neg_mul_neg]
    exact mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr hg))
  · have hv_pos : 0 < ‖-τ • g z‖ := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le]
      exact mul_pos hτ (norm_pos_iff.mpr hg)
    have hrat_pos : 0 < attenuationRatio g H τ z := div_pos hv_pos (norm_sub_pos_iff.mpr hHx)
    have hγ_nn : 0 ≤ gammaAttenuation g H τ γ z := mul_nonneg hγ0 hrat_pos.le
    have hγ_lt : gammaAttenuation g H τ γ z < attenuationRatio g H τ z := by
      rw [gammaAttenuation_apply]; nlinarith
    exact (isDescentDir_relaxedFbsPnpDir_of_lt g H hτ.le hγ_nn hγ_lt).2.2.2

/-- Exact boundary characterization at `α = attenuationRatio g H τ z`: for `0 < τ` and `g z ≠ 0`,
`relaxedFbsPnpDir g H τ (attenuationRatio g H τ z) z` is a strict descent direction at `z` if and
only if it is nonzero. -/
theorem isDescentDir_relaxedFbsPnpDir_at_ratio_iff (g H : H₁ → H₁) {τ : ℝ} {z : H₁}
    (hτ : 0 < τ) (hg : g z ≠ 0) :
    IsDescentDir g z (relaxedFbsPnpDir g H τ (attenuationRatio g H τ z) z) ↔
      relaxedFbsPnpDir g H τ (attenuationRatio g H τ z) z ≠ 0 := by
  set d := relaxedFbsPnpDir g H τ (attenuationRatio g H τ z) z
  by_cases hHx : H (fbsPnpDataStep g τ z) = fbsPnpDataStep g τ z
  · have hd : d = -τ • g z := by
      dsimp only [d]
      rw [attenuationRatio_apply, hHx, sub_self, norm_zero, div_zero, relaxedFbsPnpDir_zero]
    have hd_ne : d ≠ 0 := by
      rw [hd, neg_smul, neg_ne_zero, smul_ne_zero_iff]; exact ⟨hτ.ne', hg⟩
    have hdesc : IsDescentDir g z d := by
      rw [hd, isDescentDir_iff, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
        neg_mul_neg]
      exact mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr hg))
    exact ⟨fun _ ↦ hd_ne, fun _ ↦ hdesc⟩
  · set u := H (fbsPnpDataStep g τ z) - fbsPnpDataStep g τ z
    set v := -τ • g z
    have hu_ne : ‖u‖ ≠ 0 := (norm_sub_pos_iff.mpr hHx).ne'
    have hw_norm : ‖attenuationRatio g H τ z • u‖ = ‖v‖ := by
      rw [norm_smul, attenuationRatio_apply, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ ‖v‖ hu_ne
    have hnorm_sq : ‖d‖ ^ 2 = 2 * τ * ⟪d, -g z⟫_ℝ := by
      have hd_eq : d = v + attenuationRatio g H τ z • u :=
        relaxedFbsPnpDir_eq_neg_smul_add g H τ _ z
      have hinner_v : ⟪v, d⟫_ℝ = τ * ⟪d, -g z⟫_ℝ := by
        rw [real_inner_comm]; dsimp only [v]; rw [neg_smul, ← smul_neg, real_inner_smul_right]
      have hadd : ⟪v, d⟫_ℝ = ‖v‖ ^ 2 + ⟪v, attenuationRatio g H τ z • u⟫_ℝ := by
        rw [hd_eq, inner_add_right, real_inner_self_eq_norm_sq]
      rw [hd_eq, norm_add_sq_real, hw_norm, ← hd_eq]
      linarith
    rw [isDescentDir_iff, ← norm_pos_iff]
    refine ⟨fun hpos ↦ ?_, fun hdn ↦ ?_⟩
    · have hsq_pos : 0 < ‖d‖ ^ 2 := by rw [hnorm_sq]; positivity
      nlinarith [norm_nonneg d]
    · have hsq_pos : 0 < 2 * τ * ⟪d, -g z⟫_ℝ := by rw [← hnorm_sq]; exact sq_pos_of_pos hdn
      nlinarith

end HilbertRelaxedDescent

/-- Counterexample at the attenuation upper boundary `α = attenuationRatio` (`γ = 1`): on
`EuclideanSpace ℝ (Fin 2)` there exists a firmly nonexpansive, `(1 / 2)`-Lipschitz denoiser `H` in
the strong-denoiser regime (`‖H x₁ - x₁‖ > ‖-τ • lsGrad A b_δ z₀‖`, `0 < α ≤ attenuationRatio < 1`)
for which `relaxedFbsPnpDir` vanishes at `α = attenuationRatio` and fails `IsDescentDir`. -/
theorem erratum4_attenuation_boundary_counterexample :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let g := lsGrad A b_δ
      let z₀ : EuclideanSpace ℝ (Fin 2) := 0
      let x₁ := fbsPnpDataStep g τ z₀
      let α := attenuationRatio g H τ z₀
      Function.Bijective A ∧ 0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧ b_δ ≠ 0 ∧
      IsFirmlyNonexpansive H ∧ LipschitzWith (1 / 2) H ∧
      ‖H x₁ - x₁‖ > ‖-τ • g z₀‖ ∧
      α = gammaAttenuation g H τ 1 z₀ ∧
      0 < α ∧ α ≤ attenuationRatio g H τ z₀ ∧ attenuationRatio g H τ z₀ < 1 ∧
      relaxedFbsPnpDir g H τ α z₀ = 0 ∧
      ¬ IsDescentDir g z₀ (relaxedFbsPnpDir g H τ α z₀) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ !₂[-1 + (1 / 2) * (u 0 - 1), (1 / 2) * u 1]
  have hH_aff : H = fun u ↦ (1 / 2 : ℝ) • u + !₂[-3 / 2, 0] := by
    ext u j; (fin_cases j <;> simp [H]); ring
  have hfirm : IsFirmlyNonexpansive H := by
    rw [hH_aff]; exact isFirmlyNonexpansive_smul_add (by norm_num) (by norm_num) !₂[-3 / 2, 0]
  have hlip : LipschitzWith (1 / 2) H :=
    lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ by
      have hdiff : H u - H v = (1 / 2 : ℝ) • (u - v) := by rw [hH_aff]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs]; norm_num
  refine ⟨b_δ, H, 1 / 4, ?_⟩; dsimp only
  have hx1 : fbsPnpDataStep (lsGrad A b_δ) (1 / 4) 0 = !₂[1, 0] := by
    rw [fbsPnpDataStep_apply, lsGrad_id_apply]
    ext j; fin_cases j <;> simp [b_δ]
  have hnorm_g : ‖-(1 / 4 : ℝ) • lsGrad A b_δ 0‖ = 1 := by
    have hsq : ‖-(1 / 4 : ℝ) • lsGrad A b_δ 0‖ ^ 2 = 1 ^ 2 := by
      rw [lsGrad_id_apply, norm_sq_finTwo]
      simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      norm_num
    nlinarith [norm_nonneg (-(1 / 4 : ℝ) • lsGrad A b_δ 0)]
  have hnorm_H : ‖H (!₂[1, 0]) - !₂[1, 0]‖ = 2 := by
    have hsq : ‖H (!₂[1, 0]) - !₂[1, 0]‖ ^ 2 = 2 ^ 2 := by
      rw [norm_sq_finTwo]
      simp only [H, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      norm_num
    nlinarith [norm_nonneg (H (!₂[1, 0]) - !₂[1, 0])]
  have hα : attenuationRatio (lsGrad A b_δ) H (1 / 4) 0 = 1 / 2 := by
    rw [attenuationRatio_apply, hx1, hnorm_g, hnorm_H]
  have hdir0 : relaxedFbsPnpDir (lsGrad A b_δ) H (1 / 4)
      (attenuationRatio (lsGrad A b_δ) H (1 / 4) 0) 0 = 0 := by
    rw [relaxedFbsPnpDir_apply, hx1, hα, relaxedDenoise_apply, sub_zero]
    ext j; (fin_cases j <;> simp [H]); norm_num
  refine ⟨Function.bijective_id, by norm_num, by rw [opNorm_id_finTwo]; norm_num, ?_,
    hfirm, hlip, ?_, by rw [gammaAttenuation_apply, one_mul], by rw [hα]; norm_num, le_rfl,
    by rw [hα]; norm_num, hdir0, ?_⟩
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b_δ] at this
  · rw [hx1, hnorm_g, hnorm_H]; norm_num
  · rw [hdir0, isDescentDir_iff, inner_zero_left]; exact lt_irrefl 0

section CriterionSelection

/-- On the compactified relaxation interval `Set.Icc (0 : ℝ) 1`, any continuous selection criterion
`S : E → ℝ` attains a global minimum along `α ↦ S (relaxedDenoise H α x)`. -/
theorem exists_isMinOn_relaxedDenoise_Icc {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (H : E → E) {S : E → ℝ} (hS : Continuous S)
    (x : E) :
    ∃ α₀ ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun α ↦ S (relaxedDenoise H α x)) (Set.Icc 0 1) α₀ := by
  have hcont : Continuous fun α : ℝ ↦ S (relaxedDenoise H α x) :=
    hS.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn

/-- On any compact strength range `Set.Icc σ_min σ_max` (`σ_min ≤ σ_max`), if `σ ↦ H_fam σ x` is
continuous on `Set.Icc σ_min σ_max` and `S` is continuous, `σ ↦ S (H_fam σ x)` attains a global
minimum on `Set.Icc σ_min σ_max`. -/
theorem exists_isMinOn_denoiserStrength_Icc {E : Type*} [TopologicalSpace E]
    (H_fam : ℝ → E → E) {S : E → ℝ} {x : E} {σ_min σ_max : ℝ} (hσ : σ_min ≤ σ_max)
    (hH : ContinuousOn (fun σ ↦ H_fam σ x) (Set.Icc σ_min σ_max)) (hS : Continuous S) :
    ∃ σ₀ ∈ Set.Icc σ_min σ_max,
      IsMinOn (fun σ ↦ S (H_fam σ x)) (Set.Icc σ_min σ_max) σ₀ :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hσ) (hS.comp_continuousOn hH)

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` that minimizing a continuous nonnegative
selection criterion `S (relaxedDenoise H α x)` over `α ∈ (0, 1]` (or `[0, 1]`) for a firmly
nonexpansive denoiser `H` need not be convex and can admit multiple distinct global minimizers. -/
theorem exists_not_convexOn_relaxedDenoise :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsFirmlyNonexpansive H ∧ Continuous S ∧ (∀ u, 0 ≤ S u) ∧
      ¬ ConvexOn ℝ (Set.Ioc 0 1) (fun α ↦ S (relaxedDenoise H α x)) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 1) (fun α ↦ S (relaxedDenoise H α x)) ∧
      ∃ α₁ ∈ Set.Ioc (0 : ℝ) 1, ∃ α₂ ∈ Set.Ioc (0 : ℝ) 1, α₁ ≠ α₂ ∧
        IsMinOn (fun α ↦ S (relaxedDenoise H α x)) (Set.Ioc 0 1) α₁ ∧
        IsMinOn (fun α ↦ S (relaxedDenoise H α x)) (Set.Ioc 0 1) α₂ := by
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[2, u 1]
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (‖u‖ ^ 2 - 1) ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  have hS_cont : Continuous S := ((continuous_norm.pow 2).sub continuous_const).pow 2
  have hval : ∀ α : ℝ, S (relaxedDenoise H α x) = ((4 * α - 2) ^ 2 - 1) ^ 2 := fun α ↦ by
    dsimp only [S]; rw [relaxedDenoise_apply, norm_sq_finTwo]
    simp only [H, x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnot_Ioc : ¬ ConvexOn ℝ (Set.Ioc 0 1) (fun α ↦ S (relaxedDenoise H α x)) := by
    intro hconv
    have hmid := hconv.2 (show (1 / 4 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      (show (3 / 4 : ℝ) ∈ Set.Ioc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (1 / 4) + (1 / 2) * (3 / 4) = 1 / 2 by norm_num,
      hval] at hmid
    norm_num at hmid
  refine ⟨H, S, x, isFirmlyNonexpansive_constFirst 2, hS_cont, fun u ↦ sq_nonneg _, hnot_Ioc,
    fun hconv ↦ hnot_Ioc (hconv.subset Set.Ioc_subset_Icc_self (convex_Ioc 0 1)),
    1 / 4, by norm_num, 3 / 4, by norm_num, by norm_num, ?_, ?_⟩
  · exact isMinOn_iff.mpr fun α _ ↦ by rw [hval, hval]; norm_num; exact sq_nonneg _
  · exact isMinOn_iff.mpr fun α _ ↦ by rw [hval, hval]; norm_num; exact sq_nonneg _

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` that minimizing `S (relaxedDenoise H α x)` over
the half-open interval `(0, 1]` need not admit a global minimizer even for `S = lsDiscrepancy A b_δ`
and a firmly nonexpansive denoiser `H`. -/
theorem exists_no_isMinOn_relaxedDenoise_Ioc :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let S := lsDiscrepancy A b_δ
      IsFirmlyNonexpansive H ∧ Continuous S ∧ ConvexOn ℝ Set.univ S ∧ H x ≠ x ∧
      ¬ ∃ α₀ ∈ Set.Ioc (0 : ℝ) 1,
        IsMinOn (fun α ↦ S (relaxedDenoise H α x)) (Set.Ioc 0 1) α₀ := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[2, u 1]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hval : ∀ α : ℝ, lsDiscrepancy A b_δ (relaxedDenoise H α x) = α ^ 2 := fun α ↦ by
    rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, relaxedDenoise_apply, norm_sq_finTwo]
    simp only [H, x, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨b_δ, H, x, isFirmlyNonexpansive_constFirst 2, continuous_lsDiscrepancy A b_δ,
    convexOn_lsDiscrepancy A b_δ, ?_, ?_⟩
  · intro heq; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [H, x] at this
  · rintro ⟨α₀, ⟨hα₀_pos, hα₀_le⟩, hmin⟩
    have hle := isMinOn_iff.mp hmin (α₀ / 2) ⟨by linarith, by linarith⟩
    change lsDiscrepancy A b_δ (relaxedDenoise H α₀ x) ≤
      lsDiscrepancy A b_δ (relaxedDenoise H (α₀ / 2) x) at hle
    rw [hval, hval] at hle
    nlinarith [sq_pos_of_pos hα₀_pos]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` that a unique global minimizer `α₀ ∈ (0, 1]` of
`α ↦ S (relaxedDenoise H α (fbsPnpDataStep g τ z₀))` can attenuate the strong denoiser yet still
fail `IsDescentDir g z₀ (relaxedFbsPnpDir g H τ α₀ z₀)`. -/
theorem exists_isMinOn_relaxedDenoise_Ioc_not_isDescentDir :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : EuclideanSpace ℝ (Fin 2) → ℝ) (τ α₀ : ℝ),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let g := lsGrad A b_δ
      let z₀ : EuclideanSpace ℝ (Fin 2) := 0
      let x₁ := fbsPnpDataStep g τ z₀
      0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧ IsFirmlyNonexpansive H ∧ Continuous S ∧
      ‖H x₁ - x₁‖ > ‖-τ • g z₀‖ ∧
      α₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsMinOn (fun α ↦ S (relaxedDenoise H α x₁)) (Set.Ioc 0 1) α₀ ∧
      ‖relaxedDenoise H α₀ x₁ - x₁‖ < ‖H x₁ - x₁‖ ∧
      ¬ IsDescentDir g z₀ (relaxedFbsPnpDir g H τ α₀ z₀) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[-2, u 1]
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := lsDiscrepancy A !₂[-1 / 2, 0]
  refine ⟨b_δ, H, S, 1 / 4, 1 / 2, ?_⟩; dsimp only
  have hx1 : fbsPnpDataStep (lsGrad A b_δ) (1 / 4) 0 = !₂[1, 0] := by
    rw [fbsPnpDataStep_apply, lsGrad_id_apply]
    ext j; fin_cases j <;> simp [b_δ]
  refine ⟨by norm_num, by rw [opNorm_id_finTwo]; norm_num, isFirmlyNonexpansive_constFirst (-2),
    continuous_lsDiscrepancy A _, ?_, by norm_num, ?_, ?_, ?_⟩
  · refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hx1, lsGrad_id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num
  · refine isMinOn_iff.mpr fun α _ ↦ ?_
    dsimp only [S]
    rw [hx1, lsDiscrepancy_apply, lsDiscrepancy_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, relaxedDenoise_apply, relaxedDenoise_apply, norm_sq_finTwo,
      norm_sq_finTwo]
    simp only [H, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num; exact sq_nonneg _
  · rw [norm_relaxedDenoise_sub, hx1]
    have hpos : 0 < ‖H (!₂[1, 0]) - !₂[1, 0]‖ := by
      refine norm_sub_pos_iff.mpr fun heq ↦ ?_
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp only [H, Fin.isValue, Matrix.cons_val_zero] at this; norm_num at this
    norm_num; linarith
  · rw [isDescentDir_iff, relaxedFbsPnpDir_apply, hx1, relaxedDenoise_apply, lsGrad_id_apply,
      inner_finTwo]
    simp only [H, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul]
    norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` that minimizing a strictly convex quadratic
selection criterion `S (H_fam σ x)` over a compact strength interval `[σ_min, σ_max]` for a
proximal-type firmly nonexpansive denoiser family `H_fam σ` need not be convex in `σ`. -/
theorem exists_not_convexOn_denoiserStrength :
    ∃ (H_fam : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
      (σ_min σ_max : ℝ),
      σ_min < σ_max ∧
      (∀ σ ∈ Set.Icc σ_min σ_max, IsFirmlyNonexpansive (H_fam σ)) ∧
      ContinuousOn (fun σ ↦ H_fam σ x) (Set.Icc σ_min σ_max) ∧
      Continuous S ∧ ConvexOn ℝ Set.univ S ∧
      ¬ ConvexOn ℝ (Set.Icc σ_min σ_max) (fun σ ↦ S (H_fam σ x)) := by
  let H_fam : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun σ u ↦ (1 / (1 + max σ 0) : ℝ) • u
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := lsDiscrepancy A x
  have hfirm : ∀ σ ∈ Set.Icc (0 : ℝ) 3, IsFirmlyNonexpansive (H_fam σ) := by
    intro σ ⟨hσ0, _⟩
    have hfun : H_fam σ = fun u ↦ (1 / (1 + σ) : ℝ) • u + 0 := by
      ext u j; simp [H_fam, max_eq_left hσ0]
    rw [hfun]
    exact isFirmlyNonexpansive_smul_add (by positivity)
      (by rw [div_le_one (by linarith)]; linarith) 0
  have hH_cont : ContinuousOn (fun σ ↦ H_fam σ x) (Set.Icc 0 3) := by
    refine Continuous.continuousOn ?_
    refine ((continuous_const.div
      (continuous_const.add (continuous_id.max continuous_const)) ?_).smul continuous_const)
    intro σ h0; simp only [Pi.add_apply, id_eq] at h0; linarith [le_max_right σ (0 : ℝ)]
  refine ⟨H_fam, S, x, 0, 3, by norm_num, hfirm, hH_cont, continuous_lsDiscrepancy A x,
    convexOn_lsDiscrepancy A x, ?_⟩
  intro hconv
  have hmid := hconv.2 (show (1 : ℝ) ∈ Set.Icc 0 3 by norm_num)
    (show (3 : ℝ) ∈ Set.Icc 0 3 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [S, lsDiscrepancy_apply, A, ContinuousLinearMap.id_apply, H_fam, smul_eq_mul,
    show (1 / 2 : ℝ) * 1 + (1 / 2) * 3 = 2 by norm_num, norm_sq_finTwo, x, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, PiLp.smul_apply] at hmid
  norm_num at hmid

end CriterionSelection

end AttenuatingStrongDenoisers

/-! ### 6. Fast Forward–Backward Splitting PnP (`Fast FBS-PnP` / `FISTA-PnP`) -/

section FastFbsPnp

/-- Extrapolation momentum coefficient `(t k - 1) / t (k + 1)` associated with a weight sequence
`t : ℕ → ℝ` at 0-based step `k`. -/
@[nolint defsWithUnderscore]
noncomputable def fistaMomentum (t : ℕ → ℝ) (k : ℕ) : ℝ := (t k - 1) / t (k + 1)
theorem fistaMomentum_def (t : ℕ → ℝ) :
    fistaMomentum t = fun k ↦ (t k - 1) / t (k + 1) := by rfl
@[simp, grind =] theorem fistaMomentum_apply (t : ℕ → ℝ) (k : ℕ) :
    fistaMomentum t k = (t k - 1) / t (k + 1) := by rfl

/-- Whenever `t 0 = 1`, the initial momentum coefficient `fistaMomentum t 0` vanishes. -/
theorem fistaMomentum_zero_of_zero_eq_one {t : ℕ → ℝ} (ht0 : t 0 = 1) :
    fistaMomentum t 0 = 0 := by
  rw [fistaMomentum_apply, ht0, sub_self, zero_div]

/-- Initial canonical Nesterov momentum `fistaMomentum TauCeti.nesterovWeight 0 = 0`. -/
theorem fistaMomentum_nesterovWeight_zero :
    fistaMomentum TauCeti.nesterovWeight 0 = 0 :=
  fistaMomentum_zero_of_zero_eq_one TauCeti.nesterovWeight_zero

/-- Every momentum coefficient of any `TauCeti.IsNesterovWeightSeq` is nonnegative. -/
theorem fistaMomentum_nonneg_of_isNesterovWeightSeq {t : ℕ → ℝ}
    (ht : TauCeti.IsNesterovWeightSeq t) (k : ℕ) : 0 ≤ fistaMomentum t k :=
  div_nonneg (sub_nonneg.mpr (ht.one_le k)) (ht.nonneg (k + 1))

/-- Every canonical Nesterov momentum coefficient is nonnegative. -/
theorem fistaMomentum_nesterovWeight_nonneg (k : ℕ) :
    0 ≤ fistaMomentum TauCeti.nesterovWeight k :=
  fistaMomentum_nonneg_of_isNesterovWeightSeq TauCeti.isNesterovWeightSeq_nesterovWeight k

/-- Every canonical Nesterov momentum coefficient is strictly less than `1`. -/
theorem fistaMomentum_nesterovWeight_lt_one (k : ℕ) :
    fistaMomentum TauCeti.nesterovWeight k < 1 := by
  rw [fistaMomentum_apply, div_lt_one (TauCeti.nesterovWeight_pos (k + 1))]
  linarith [TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self k)]

section ModuleFastFbsPnp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In-place Fast FBS-PnP iterate sequence updating `zPrev = fastFbsPnpIter ... k` via
`zHalf = fbsPnpStep g (H k) (τ k) zPrev` followed by the momentum step
`zHalf + fistaMomentum t k • (zHalf - zPrev)`. -/
@[nolint defsWithUnderscore]
noncomputable def fastFbsPnpIter (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
    let zPrev := fastFbsPnpIter g H τ t z₀ k
    let zHalf := fbsPnpStep g (H k) (τ k) zPrev
    zHalf + fistaMomentum t k • (zHalf - zPrev)
theorem fastFbsPnpIter_def (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fastFbsPnpIter g H τ t z₀ k =
      Nat.casesOn k z₀ fun m ↦
        let zPrev := fastFbsPnpIter g H τ t z₀ m
        let zHalf := fbsPnpStep g (H m) (τ m) zPrev
        zHalf + fistaMomentum t m • (zHalf - zPrev) := by
  cases k <;> rfl
@[simp, grind =] theorem fastFbsPnpIter_zero (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (z₀ : E) :
    fastFbsPnpIter g H τ t z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem fastFbsPnpIter_succ (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (z₀ : E)
    (k : ℕ) :
    fastFbsPnpIter g H τ t z₀ (k + 1) =
      fbsPnpStep g (H k) (τ k) (fastFbsPnpIter g H τ t z₀ k) +
        fistaMomentum t k •
          (fbsPnpStep g (H k) (τ k) (fastFbsPnpIter g H τ t z₀ k) -
            fastFbsPnpIter g H τ t z₀ k) := by rfl

/-- When `t 0 = 1`, the first Fast FBS-PnP iterate coincides with the first vanilla FBS-PnP
iterate. -/
theorem fastFbsPnpIter_one_eq_fbsPnpIter_one (g : E → E) (H : ℕ → E → E) (τ : ℕ → ℝ)
    {t : ℕ → ℝ} (ht0 : t 0 = 1) (z₀ : E) :
    fastFbsPnpIter g H τ t z₀ 1 = fbsPnpIter g H τ z₀ 1 := by
  rw [fastFbsPnpIter_succ, fastFbsPnpIter_zero, fistaMomentum_zero_of_zero_eq_one ht0,
    zero_smul, add_zero, fbsPnpIter_succ, fbsPnpIter_zero]

/-- Exact step-direction scaling identity: the displacement `fastFbsPnpIter ... (k + 1) -
fastFbsPnpIter ... k` equals `(1 + fistaMomentum t k) • fbsPnpDir g (H k) (τ k) z_k`. -/
theorem fastFbsPnpIter_succ_sub_eq (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    fastFbsPnpIter g H τ t z₀ (k + 1) - fastFbsPnpIter g H τ t z₀ k =
      (1 + fistaMomentum t k) •
        fbsPnpDir g (H k) (τ k) (fastFbsPnpIter g H τ t z₀ k) := by
  rw [fastFbsPnpIter_succ, fbsPnpDir_apply, add_smul, one_smul]; abel

/-- Coupled two-sequence Beck–Teboulle FISTA-PnP state recursion `(x_k, y_k)` starting from
`(x₀, x₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def fistaPnpState (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := fistaPnpState g H τ t x₀ k
    let xNext := fbsPnpStep g (H k) (τ k) p.2
    (xNext, xNext + fistaMomentum t k • (xNext - p.1))
theorem fistaPnpState_def (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    fistaPnpState g H τ t x₀ k =
      Nat.casesOn k (x₀, x₀) fun m ↦
        let p := fistaPnpState g H τ t x₀ m
        let xNext := fbsPnpStep g (H m) (τ m) p.2
        (xNext, xNext + fistaMomentum t m • (xNext - p.1)) := by
  cases k <;> rfl
@[simp, grind =] theorem fistaPnpState_zero (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (x₀ : E) :
    fistaPnpState g H τ t x₀ 0 = (x₀, x₀) := by rfl
@[simp, grind =] theorem fistaPnpState_succ (g : E → E) (H : ℕ → E → E) (τ t : ℕ → ℝ) (x₀ : E)
    (k : ℕ) :
    fistaPnpState g H τ t x₀ (k + 1) =
      (fbsPnpStep g (H k) (τ k) (fistaPnpState g H τ t x₀ k).2,
        fbsPnpStep g (H k) (τ k) (fistaPnpState g H τ t x₀ k).2 +
          fistaMomentum t k •
            (fbsPnpStep g (H k) (τ k) (fistaPnpState g H τ t x₀ k).2 -
              (fistaPnpState g H τ t x₀ k).1)) := by rfl

end ModuleFastFbsPnp

/-- When `H` is the constant proximal denoiser `TauCeti.proximalMap ψ γ` with step `γ`,
`fistaPnpState` coincides at every iterate with `TauCeti.fistaState`. -/
theorem fistaPnpState_proximalMap_eq_fistaState {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaPnpState g (fun _ ↦ TauCeti.proximalMap ψ γ) (fun _ ↦ (γ : ℝ)) t x₀ k =
      TauCeti.fistaState g ψ γ t x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fistaPnpState_succ, TauCeti.fistaState_succ, ih,
      fbsPnpStep_proximalMap_eq_proxGradStep, fistaMomentum_apply]

section HilbertFastFbsPnp

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Whenever `-1 < fistaMomentum t k` (in particular for every admissible Nesterov weight
sequence), the Fast FBS-PnP step displacement from `fastFbsPnpIter ... k` is a strict descent
direction if and only if the underlying unaccelerated `fbsPnpDir` step is a strict descent
direction. -/
theorem isDescentDir_fastFbsPnpIter_sub_iff (g : H₁ → H₁) (H : ℕ → H₁ → H₁) (τ : ℕ → ℝ)
    {t : ℕ → ℝ} (z₀ : H₁) {k : ℕ} (hmom : -1 < fistaMomentum t k) :
    IsDescentDir g (fastFbsPnpIter g H τ t z₀ k)
        (fastFbsPnpIter g H τ t z₀ (k + 1) - fastFbsPnpIter g H τ t z₀ k) ↔
      IsDescentDir g (fastFbsPnpIter g H τ t z₀ k)
        (fbsPnpDir g (H k) (τ k) (fastFbsPnpIter g H τ t z₀ k)) := by
  rw [fastFbsPnpIter_succ_sub_eq]
  exact isDescentDir_smul_left_iff (by linarith : 0 < 1 + fistaMomentum t k)

/-- Under any `TauCeti.IsNesterovWeightSeq t`, if the denoising norm bound holds at every step
`i < k` (`1 ≤ k`, `(k : ℕ∞) ≤ kMax`, `0 ≤ τ i`), `fastFbsPnpIter g H τ t z₀ k` belongs to
`structuredFamilyI3 g z₀ kMax`. -/
theorem fastFbsPnpIter_mem_structuredFamilyI3 (g : H₁ → H₁) (H : ℕ → H₁ → H₁)
    {τ t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t) {z₀ : H₁} {k : ℕ} {kMax : ℕ∞}
    (hk1 : 1 ≤ k) (hkMax : (k : ℕ∞) ≤ kMax) (hτ : ∀ i < k, 0 ≤ τ i)
    (hnorm : ∀ i < k,
      let z_i := fastFbsPnpIter g H τ t z₀ i
      ‖H i (fbsPnpDataStep g (τ i) z_i) - fbsPnpDataStep g (τ i) z_i‖ < ‖-(τ i) • g z_i‖) :
    fastFbsPnpIter g H τ t z₀ k ∈ structuredFamilyI3 g z₀ kMax := by
  let z := fastFbsPnpIter g H τ t z₀
  let d : ℕ → H₁ := fun i ↦ z (i + 1) - z i
  have hiter : ∀ m, iterFromSteps z₀ d m = z m := fun m ↦ by
    induction m with
    | zero => rw [iterFromSteps_zero]; rfl
    | succ m ih => rw [iterFromSteps_succ, ih]; dsimp only [d]; abel
  refine mem_structuredFamilyI3_iff.mpr ⟨d, k, hk1, hkMax, fun i hi ↦ ?_, (hiter k).symm⟩
  rw [hiter i]
  have hmom : -1 < fistaMomentum t i :=
    lt_of_lt_of_le (by norm_num) (fistaMomentum_nonneg_of_isNesterovWeightSeq ht i)
  exact (isDescentDir_fastFbsPnpIter_sub_iff g H τ z₀ hmom).mpr
    (isDescentDir_fbsPnpDir_of_norm_lt g (H i) (hτ i hi) (hnorm i hi)).2.2.2

end HilbertFastFbsPnp

end FastFbsPnp

end Papers.arxiv_2106_07795
