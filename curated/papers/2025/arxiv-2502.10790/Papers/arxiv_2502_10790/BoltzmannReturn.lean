module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.BoltzmannTaylor
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Regularized Return Expansion and Soft Bellman Optimality

Section 2.2 and Section 6 (`L1196-1271`) of Yann Ollivier, *Which Features are Best for Successor
Features?* (`arXiv:2502.10790v1`): global remainder bounds and the $O(1 / T^2)$ regularized return
expansion for Boltzmann policies $\pi = \mathrm{Bolt}_{\pi_0}(\hat Q)$, the $\pi_0$-tilted soft
Bellman contraction and exact soft optimal policy, and $O(1 / T^2)$ regularized optimality of
$\mathrm{Bolt}_{\pi_0}(Q^{\pi_0}_r)$ over all stochastic policies under standard Lean axioms.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 2.2 (`L394-515`) and
Section 6 (`L1196-1271`).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset InformationTheory Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section BoltzmannReturnExpansion

private lemma norm_inv_one_sub_smul_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (w : ι → ℝ) : ‖(1 - γ • M)⁻¹ *ᵥ w‖ ≤ (1 - γ)⁻¹ * ‖w‖ := by
  let x := (1 - γ • M)⁻¹ *ᵥ w
  have hunit := isUnit_one_sub_smul_of_isStochasticMatrix hM (by rwa [abs_of_nonneg hγ₀])
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hx : (1 - γ • M) *ᵥ x = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hstep : ‖x‖ ≤ ‖w‖ + γ * ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg w)
      (mul_nonneg hγ₀ (norm_nonneg x)))).mpr fun i ↦ by
      have hi := congrFun hx i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hMx : |(M *ᵥ x) i| ≤ ‖x‖ := by
        calc |∑ j, M i j * x j|
            ≤ ∑ j, M i j * ‖x‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (hM.nonneg i j)
          _ = ‖x‖ := by rw [← Finset.sum_mul, hM.row_sum i, one_mul]
      rw [Real.norm_eq_abs, show x i = w i + γ * (M *ᵥ x) i by linarith]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
      · rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left hMx hγ₀
  exact (le_inv_mul_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith)

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma valueFunction_eq_inv_mulVec [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    valueFunction P r γ π = (1 - γ • mdpPolicyTransitionMatrix P π)⁻¹ *ᵥ mdpPolicyCost r π := by
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM (by rwa [abs_of_nonneg hγ₀]))
  have hbell : (1 - γ • mdpPolicyTransitionMatrix P π) *ᵥ valueFunction P r γ π =
      mdpPolicyCost r π := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext s
    have hs := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP r hγ₀ hγ₁ hπ) s
    rw [← valueFunction_def] at hs
    simp only [mdpPolicyBellmanOp_apply] at hs
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [← hbell, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma stationary_dotProduct_inv_mulVec [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {μ : S → ℝ} (hstat : IsStationaryMeasure M μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ) :
    μ ⬝ᵥ ((1 - γ • M)⁻¹ *ᵥ w) = (1 - γ)⁻¹ * (μ ⬝ᵥ w) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM (by rwa [abs_of_nonneg hγ₀]))
  have hμ : μ ᵥ* (1 - γ • M) = (1 - γ) • μ := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, hstat, sub_smul, one_smul]
  have hinv : μ ᵥ* (1 - γ • M)⁻¹ = (1 - γ)⁻¹ • μ := by
    have h1 : (1 - γ) • (μ ᵥ* (1 - γ • M)⁻¹) = μ := by
      rw [← Matrix.smul_vecMul, ← hμ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet,
        Matrix.vecMul_one]
    rw [← inv_smul_smul₀ (sub_ne_zero.mpr hγ₁.ne') (μ ᵥ* (1 - γ • M)⁻¹), h1]
  rw [Matrix.dotProduct_mulVec, hinv, smul_dotProduct, smul_eq_mul]

private lemma resolvent_diff_mulVec_norm_le [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) (f : S × A → ℝ) (w : S → ℝ) :
    ‖((1 - γ • mdpPolicyTransitionMatrix P (boltzmannPolicy π₀ T f))⁻¹ -
        (1 - γ • mdpPolicyTransitionMatrix P π₀)⁻¹) *ᵥ w‖ ≤
      2 * (1 - γ)⁻¹ ^ 2 * ‖f‖ * ‖w‖ / T := by
  let π := boltzmannPolicy π₀ T f
  let M₁ := mdpPolicyTransitionMatrix P π
  let M₂ := mdpPolicyTransitionMatrix P π₀
  have hM₁ := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_boltzmannPolicy hπ₀ T f)
  have hM₂ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₀
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM₁ (by rwa [abs_of_nonneg hγ₀]))
  have hd₂ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM₂ (by rwa [abs_of_nonneg hγ₀]))
  have hres : (1 - γ • M₁)⁻¹ - (1 - γ • M₂)⁻¹ =
      γ • ((1 - γ • M₁)⁻¹ * (M₁ - M₂) * (1 - γ • M₂)⁻¹) := by
    have hsub : (1 - γ • M₂) - (1 - γ • M₁) = γ • (M₁ - M₂) := by
      rw [smul_sub]; abel
    calc (1 - γ • M₁)⁻¹ - (1 - γ • M₂)⁻¹
        = (1 - γ • M₁)⁻¹ * ((1 - γ • M₂) * (1 - γ • M₂)⁻¹) -
            ((1 - γ • M₁)⁻¹ * (1 - γ • M₁)) * (1 - γ • M₂)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hd₂, Matrix.nonsing_inv_mul _ hd₁, Matrix.mul_one,
            Matrix.one_mul]
      _ = (1 - γ • M₁)⁻¹ * ((1 - γ • M₂) - (1 - γ • M₁)) * (1 - γ • M₂)⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = γ • ((1 - γ • M₁)⁻¹ * (M₁ - M₂) * (1 - γ • M₂)⁻¹) := by
          rw [hsub, Matrix.mul_smul, Matrix.smul_mul]
  let u := (1 - γ • M₂)⁻¹ *ᵥ w
  have hu : ‖u‖ ≤ (1 - γ)⁻¹ * ‖w‖ := norm_inv_one_sub_smul_mulVec_le hM₂ hγ₀ hγ₁ w
  have hdiff_u : ‖(M₁ - M₂) *ᵥ u‖ ≤ (2 * ‖f‖ / T) * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (by positivity) hT.le)
      (norm_nonneg u))).mpr fun s ↦ by
      have hrow : ((M₁ - M₂) *ᵥ u) s =
          ∑ a : A, (π s a - π₀ s a) * ∑ s' : S, P s a s' * u s' := by
        rw [Matrix.sub_mulVec]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, M₁, M₂,
          mdpPolicyTransitionMatrix_apply]
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ x : S, ((∑ a : A, P s a x * π s a) * u x -
            (∑ a : A, P s a x * π₀ s a) * u x) =
            ∑ x : S, ∑ a : A, (π s a - π₀ s a) * (P s a x * u x) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      rw [Real.norm_eq_abs, hrow]
      calc |∑ a : A, (π s a - π₀ s a) * ∑ s' : S, P s a s' * u s'|
          ≤ ∑ a : A, |π s a - π₀ s a| * ‖u‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |∑ s' : S, P s a s' * u s'|
                  ≤ ∑ s' : S, P s a s' * ‖u‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
                    Finset.sum_le_sum fun s' _ ↦ by
                      rw [abs_mul, abs_of_nonneg (hP.nonneg s a s')]
                      exact mul_le_mul_of_nonneg_left
                        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u s')
                        (hP.nonneg s a s')
                _ = ‖u‖ := by rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
        _ ≤ (2 * ‖f‖ / T) * ‖u‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_abs_boltzmannPolicy_sub_le hπ₀ hT f s)
            (norm_nonneg u)
  rw [hres, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hγ₀]
  have h1 := norm_inv_one_sub_smul_mulVec_le hM₁ hγ₀ hγ₁ ((M₁ - M₂) *ᵥ u)
  have hα : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
  calc γ * ‖(1 - γ • M₁)⁻¹ *ᵥ ((M₁ - M₂) *ᵥ u)‖
      ≤ 1 * ((1 - γ)⁻¹ * ((2 * ‖f‖ / T) * ((1 - γ)⁻¹ * ‖w‖))) := by
        refine mul_le_mul hγ₁.le (h1.trans (mul_le_mul_of_nonneg_left
          (hdiff_u.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hα))
          (norm_nonneg _) zero_le_one
    _ = 2 * (1 - γ)⁻¹ ^ 2 * ‖f‖ * ‖w‖ / T := by ring

private lemma norm_qValue_and_adv_le {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) :
    ‖qValue P r γ π₀‖ ≤ (1 - γ)⁻¹ * ‖Function.uncurry r‖ ∧
      ‖advantageFunction P r γ π₀‖ ≤ 2 * (1 - γ)⁻¹ * ‖Function.uncurry r‖ := by
  classical
  have hq : ‖qValue P r γ π₀‖ ≤ (1 - γ)⁻¹ * ‖Function.uncurry r‖ := by
    rw [qValue_eq_inv_laplacian_mulVec hP r hγ₀ hγ₁ hπ₀, laplacian_def]
    exact norm_inv_one_sub_smul_mulVec_le (isStochasticMatrix_stateActionTransition hP hπ₀)
      hγ₀ hγ₁ _
  refine ⟨hq, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_⟩
  rw [Real.norm_eq_abs, advantageFunction_apply,
    valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ₀ s]
  have hv : |∑ b : A, π₀ s b * qValue P r γ π₀ (s, b)| ≤ ‖qValue P r γ π₀‖ := by
    calc |∑ b : A, π₀ s b * qValue P r γ π₀ (s, b)|
        ≤ ∑ b : A, π₀ s b * ‖qValue P r γ π₀‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg (hπ₀.nonneg s b)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (qValue P r γ π₀) (s, b))
              (hπ₀.nonneg s b)
      _ = ‖qValue P r γ π₀‖ := by rw [← Finset.sum_mul, hπ₀.row_sum s, one_mul]
  have hqa : |qValue P r γ π₀ (s, a)| ≤ ‖qValue P r γ π₀‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (qValue P r γ π₀) (s, a)
  exact (abs_sub _ _).trans (by linarith)

private lemma perf_diff_eq [DecidableEq S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π π₀ : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπ₀ : IsStochasticMatrix π₀) :
    valueFunction P r γ π - valueFunction P r γ π₀ =
      (1 - γ • mdpPolicyTransitionMatrix P π)⁻¹ *ᵥ
        fun s ↦ ∑ a : A, (π s a - π₀ s a) * advantageFunction P r γ π₀ (s, a) := by
  let M₁ := mdpPolicyTransitionMatrix P π
  have hM₁ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM₁ (by rwa [abs_of_nonneg hγ₀]))
  have hmul : (1 - γ • M₁) *ᵥ (valueFunction P r γ π - valueFunction P r γ π₀) =
      fun s ↦ ∑ a : A, (π s a - π₀ s a) * advantageFunction P r γ π₀ (s, a) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
    ext s
    have hv₁ := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP r hγ₀ hγ₁ hπ) s
    rw [← valueFunction_def] at hv₁
    simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply,
      mdpPolicyTransitionMatrix_apply] at hv₁
    have h0 := sum_policy_mul_advantageFunction hP r hγ₀ hγ₁ hπ₀ s
    have hπv₀ : valueFunction P r γ π₀ s = ∑ a : A, π s a * valueFunction P r γ π₀ s := by
      rw [← Finset.sum_mul, hπ.row_sum s, one_mul]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, M₁,
      mdpPolicyTransitionMatrix_apply, mul_sub]
    have htrans : γ * ∑ x : S, (∑ a : A, P s a x * π s a) * valueFunction P r γ π₀ x =
        ∑ a : A, π s a * (γ * ∑ x : S, P s a x * valueFunction P r γ π₀ x) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    have hadv : ∑ a : A, (π s a - π₀ s a) * advantageFunction P r γ π₀ (s, a) =
        ∑ a : A, π s a * (r s a + γ * ∑ x : S, P s a x * valueFunction P r γ π₀ x) -
          ∑ a : A, π s a * valueFunction P r γ π₀ s := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h0, sub_zero, advantageFunction_apply, qValue_apply,
        mul_sub, Finset.sum_sub_distrib]
    have hv₁' : valueFunction P r γ π s -
        γ * ∑ x : S, (∑ a : A, P s a x * π s a) * valueFunction P r γ π x =
        ∑ a : A, π s a * r s a := by
      linarith [hv₁, show ∑ a : A, r s a * π s a = ∑ a : A, π s a * r s a from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    simp_rw [mul_add, Finset.sum_add_distrib] at hadv
    linarith [hv₁', htrans, hπv₀, hadv]
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd₁, Matrix.one_mulVec]

private lemma dotProduct_probDist_le {μ v : S → ℝ} (hμ : IsProbDist μ) : |μ ⬝ᵥ v| ≤ ‖v‖ := by
  calc |∑ s : S, μ s * v s|
      ≤ ∑ s : S, μ s * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (hμ.nonneg s)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v s) (hμ.nonneg s)
    _ = ‖v‖ := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

/-- Global cubic remainder bound for the regularized return of a Boltzmann policy:
there exists $C \ge 0$ independent of $T, r, \hat Q$ such that for all $T > 0$,
$|G^{\mathrm{Bolt}_{\pi_0}(\hat Q)}_r - (G^{\pi_0}_r + \frac{1}{2T(1-\gamma)}(\lVert Q^{\pi_0}_r
\rVert_A^2 - \lVert \hat Q - Q^{\pi_0}_r \rVert_A^2))| \le
C (\lVert \hat Q \rVert^3 + \lVert \hat Q \rVert^2 \lVert r \rVert) / T^2$. -/
theorem abs_regularizedReturn_boltzmannPolicy_sub_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ C ≥ 0, ∀ (T : ℝ), 0 < T → ∀ (r : S → A → ℝ) (qHat : S × A → ℝ),
      |regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T qHat) -
        (regularizedReturn P ρ π₀ γ T r π₀ +
          (1 / (2 * T * (1 - γ))) *
            (advNormSq ρ π₀ (qValue P r γ π₀) -
              advNormSq ρ π₀ (qHat - qValue P r γ π₀)))| ≤
        C * (‖qHat‖ ^ 3 + ‖qHat‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by
  classical
  let α := (1 - γ)⁻¹
  have hα : 0 < α := inv_pos.mpr (sub_pos.mpr hγ₁)
  refine ⟨(8 / 3) * α + 6 * α ^ 2 + 8 * α ^ 3, by positivity, fun T hT r qHat ↦ ?_⟩
  let π := boltzmannPolicy π₀ T qHat
  have hπ := isStochasticMatrix_boltzmannPolicy hπ₀ T qHat
  let ρS := stationaryStateMarginal ρ
  have hρS := isProbDist_stationaryStateMarginal hρ
  have hstatS := stationaryStateMarginal_isStationaryMeasure hπ₀ hstat
  have hM₂ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₀
  let R₁ := (1 - γ • mdpPolicyTransitionMatrix P π)⁻¹
  let R₂ := (1 - γ • mdpPolicyTransitionMatrix P π₀)⁻¹
  let A₀ := advantageFunction P r γ π₀
  let Q₀ := qValue P r γ π₀
  let δA : S → ℝ := fun s ↦ ∑ a : A, (π s a - π₀ s a) * A₀ (s, a)
  let K : S → ℝ := klPenalty π₀ T π
  have hA₀ : ‖A₀‖ ≤ 2 * α * ‖Function.uncurry r‖ := (norm_qValue_and_adv_le hP r hγ₀ hγ₁ hπ₀).2
  have hδA : ‖δA‖ ≤ 4 * α * ‖qHat‖ * ‖Function.uncurry r‖ / T :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ by
      rw [Real.norm_eq_abs]
      calc |∑ a : A, (π s a - π₀ s a) * A₀ (s, a)|
          ≤ (∑ a : A, |π s a - π₀ s a|) * ‖A₀‖ := by
            rw [Finset.sum_mul]
            exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm A₀ (s, a)) (abs_nonneg _)
        _ ≤ (2 * ‖qHat‖ / T) * (2 * α * ‖Function.uncurry r‖) :=
            mul_le_mul (sum_abs_boltzmannPolicy_sub_le hπ₀ hT qHat s) hA₀ (norm_nonneg _)
              (by positivity)
        _ = 4 * α * ‖qHat‖ * ‖Function.uncurry r‖ / T := by ring
  have hret_eq : (∑ s : S, ρS s * valueFunction P r γ π s) -
      regularizedReturn P ρ π₀ γ T r π₀ =
      α * (ρS ⬝ᵥ δA) + ρS ⬝ᵥ ((R₁ - R₂) *ᵥ δA) := by
    rw [regularizedReturn_ref, ← Finset.sum_sub_distrib]
    have hd : ∑ s : S, (ρS s * valueFunction P r γ π s - ρS s * valueFunction P r γ π₀ s) =
        ρS ⬝ᵥ (valueFunction P r γ π - valueFunction P r γ π₀) :=
      Finset.sum_congr rfl fun s _ ↦ (mul_sub _ _ _).symm
    rw [hd, perf_diff_eq hP r hγ₀ hγ₁ hπ hπ₀,
      show R₁ *ᵥ δA = R₂ *ᵥ δA + (R₁ - R₂) *ᵥ δA by rw [Matrix.sub_mulVec]; abel,
      dotProduct_add, stationary_dotProduct_inv_mulVec hM₂ hstatS hγ₀ hγ₁ δA]
  have hret_rem2 : |ρS ⬝ᵥ ((R₁ - R₂) *ᵥ δA)| ≤
      8 * α ^ 3 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by
    calc |ρS ⬝ᵥ ((R₁ - R₂) *ᵥ δA)|
        ≤ ‖(R₁ - R₂) *ᵥ δA‖ := dotProduct_probDist_le hρS
      _ ≤ 2 * α ^ 2 * ‖qHat‖ * ‖δA‖ / T :=
          resolvent_diff_mulVec_norm_le hP hπ₀ hγ₀ hγ₁ hT qHat δA
      _ ≤ 2 * α ^ 2 * ‖qHat‖ * (4 * α * ‖qHat‖ * ‖Function.uncurry r‖ / T) / T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδA (by positivity)) hT.le
      _ = 8 * α ^ 3 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by ring
  have hlead_id : (1 / T) * advInner ρ π₀ Q₀ qHat =
      ∑ s : S, ρS s * ∑ a : A,
        (π₀ s a * (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T) - π₀ s a) * A₀ (s, a) := by
    rw [advInner_def, advProjDiff_qValue hP r hγ₀ hγ₁ hπ₀, l2RhoInner_def, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [stationaryDist_eq_marginal_mul_policy hπ₀ hstat s a, advProjDiff_def]; ring
  have hret_rem1 : |α * (ρS ⬝ᵥ δA) - (α / T) * advInner ρ π₀ Q₀ qHat| ≤
      2 * α ^ 2 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by
    have hsub : α * (ρS ⬝ᵥ δA) - (α / T) * advInner ρ π₀ Q₀ qHat =
        α * ∑ s : S, ρS s * ∑ a : A,
          (π s a - π₀ s a * (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)) * A₀ (s, a) := by
      rw [show (α / T) * advInner ρ π₀ Q₀ qHat = α * ((1 / T) * advInner ρ π₀ Q₀ qHat) by ring,
        hlead_id, ← mul_sub]; congr 1
      simp only [dotProduct, δA, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsub, abs_mul, abs_of_pos hα]
    have hinner : |∑ s : S, ρS s * ∑ a : A,
          (π s a - π₀ s a * (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)) * A₀ (s, a)| ≤
        (‖qHat‖ ^ 2 / T ^ 2) * ‖A₀‖ := by
      calc |∑ s : S, ρS s * ∑ a : A,
              (π s a - π₀ s a * (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)) * A₀ (s, a)|
          ≤ ∑ s : S, ρS s * ((‖qHat‖ ^ 2 / T ^ 2) * ‖A₀‖) :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul, abs_of_nonneg (hρS.nonneg s)]
              refine mul_le_mul_of_nonneg_left ?_ (hρS.nonneg s)
              calc |∑ a : A, (π s a - π₀ s a *
                      (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)) * A₀ (s, a)|
                  ≤ (∑ a : A, |π s a - π₀ s a *
                      (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)|) * ‖A₀‖ := by
                    rw [Finset.sum_mul]
                    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left
                        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm A₀ (s, a))
                        (abs_nonneg _)
                _ ≤ (‖qHat‖ ^ 2 / T ^ 2) * ‖A₀‖ :=
                    mul_le_mul_of_nonneg_right
                      (sum_abs_boltzmannPolicy_firstOrder_le hπ₀ hT qHat s) (norm_nonneg _)
        _ = (‖qHat‖ ^ 2 / T ^ 2) * ‖A₀‖ := by rw [← Finset.sum_mul, hρS.sum_eq_one, one_mul]
    calc α * |∑ s : S, ρS s * ∑ a : A,
            (π s a - π₀ s a * (1 + qHat (s, a) / T - policyAvg π₀ qHat s / T)) * A₀ (s, a)|
        ≤ α * ((‖qHat‖ ^ 2 / T ^ 2) * (2 * α * ‖Function.uncurry r‖)) :=
          mul_le_mul_of_nonneg_left
            (hinner.trans (mul_le_mul_of_nonneg_left hA₀ (by positivity))) hα.le
      _ = 2 * α ^ 2 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by ring
  have hK_cost : mdpPolicyCost (fun s' _ ↦ K s') π = K := by
    ext s; rw [mdpPolicyCost_apply, ← Finset.mul_sum, hπ.row_sum s, mul_one]
  have hK_norm : ‖K‖ ≤ 2 * ‖qHat‖ ^ 2 / T :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (klPenalty_boltzmannPolicy_nonneg hπ₀ hT.le qHat s)]
      exact klPenalty_boltzmannPolicy_le hπ₀ hT qHat s
  have hpen_eq : ∑ s : S, ρS s * valueFunction P (fun s' _ ↦ K s') γ π s =
      α * (ρS ⬝ᵥ K) + ρS ⬝ᵥ ((R₁ - R₂) *ᵥ K) := by
    change ρS ⬝ᵥ valueFunction P (fun s' _ ↦ K s') γ π = _
    rw [valueFunction_eq_inv_mulVec hP _ hγ₀ hγ₁ hπ, hK_cost,
      show R₁ *ᵥ K = R₂ *ᵥ K + (R₁ - R₂) *ᵥ K by rw [Matrix.sub_mulVec]; abel,
      dotProduct_add, stationary_dotProduct_inv_mulVec hM₂ hstatS hγ₀ hγ₁ K]
  have hpen_rem1 : |α * (ρS ⬝ᵥ K) - (α / (2 * T)) * advNormSq ρ π₀ qHat| ≤
      (8 / 3) * α * ‖qHat‖ ^ 3 / T ^ 2 := by
    have heq : α * (ρS ⬝ᵥ K) - (α / (2 * T)) * advNormSq ρ π₀ qHat =
        α * ((∑ s : S, ρS s * K s) - (1 / (2 * T)) * advNormSq ρ π₀ qHat) := by
      simp only [dotProduct]; ring
    rw [heq, abs_mul, abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left
      (abs_expected_klPenalty_boltzmannPolicy_sub_le hπ₀ hρ hstat hT qHat) hα.le).trans_eq
      (by ring)
  have hpen_rem2 : |ρS ⬝ᵥ ((R₁ - R₂) *ᵥ K)| ≤ 4 * α ^ 2 * ‖qHat‖ ^ 3 / T ^ 2 := by
    calc |ρS ⬝ᵥ ((R₁ - R₂) *ᵥ K)|
        ≤ 2 * α ^ 2 * ‖qHat‖ * ‖K‖ / T :=
          (dotProduct_probDist_le hρS).trans
            (resolvent_diff_mulVec_norm_le hP hπ₀ hγ₀ hγ₁ hT qHat K)
      _ ≤ 2 * α ^ 2 * ‖qHat‖ * (2 * ‖qHat‖ ^ 2 / T) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_norm (by positivity)) hT.le
      _ = 4 * α ^ 2 * ‖qHat‖ ^ 3 / T ^ 2 := by ring
  have hquad : (α / T) * advInner ρ π₀ Q₀ qHat - (α / (2 * T)) * advNormSq ρ π₀ qHat =
      (1 / (2 * T * (1 - γ))) * (advNormSq ρ π₀ Q₀ - advNormSq ρ π₀ (qHat - Q₀)) := by
    have hcomm : advInner ρ π₀ qHat Q₀ = advInner ρ π₀ Q₀ qHat := by
      rw [advInner_def, advInner_def]; exact l2RhoInner_comm _ _ _
    have hexp := advNormSq_sub_eq ρ π₀ qHat Q₀
    rw [hcomm] at hexp
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
    dsimp [α]; field_simp [hT.ne', h1γ]; linarith
  have htot : regularizedReturn P ρ π₀ γ T r π -
      (regularizedReturn P ρ π₀ γ T r π₀ +
        (1 / (2 * T * (1 - γ))) * (advNormSq ρ π₀ Q₀ - advNormSq ρ π₀ (qHat - Q₀))) =
      (α * (ρS ⬝ᵥ δA) - (α / T) * advInner ρ π₀ Q₀ qHat) + ρS ⬝ᵥ ((R₁ - R₂) *ᵥ δA) -
        (α * (ρS ⬝ᵥ K) - (α / (2 * T)) * advNormSq ρ π₀ qHat) - ρS ⬝ᵥ ((R₁ - R₂) *ᵥ K) := by
    rw [regularizedReturn_eq_sub hP ρ π₀ hγ₀ hγ₁ T r hπ, ← hquad]
    linarith [hret_eq, hpen_eq]
  rw [htot]
  have habs4 : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    calc |a + b - c - d| = |(a + b) + (-c + -d)| := by ring_nf
      _ ≤ |a + b| + |-c + -d| := abs_add_le _ _
      _ ≤ (|a| + |b|) + (|-c| + |-d|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = |a| + |b| + |c| + |d| := by simp [abs_neg]; ring
  refine (habs4 _ _ _ _).trans ?_
  have hsum_le := add_le_add (add_le_add (add_le_add hret_rem1 hret_rem2) hpen_rem1) hpen_rem2
  refine hsum_le.trans ?_
  have hq3 : 0 ≤ ‖qHat‖ ^ 3 := by positivity
  have hq2r : 0 ≤ ‖qHat‖ ^ 2 * ‖Function.uncurry r‖ := by positivity
  have hnum : 2 * α ^ 2 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) +
      8 * α ^ 3 * (‖qHat‖ ^ 2 * ‖Function.uncurry r‖) +
      (8 / 3) * α * ‖qHat‖ ^ 3 + 4 * α ^ 2 * ‖qHat‖ ^ 3 ≤
      ((8 / 3) * α + 6 * α ^ 2 + 8 * α ^ 3) *
        (‖qHat‖ ^ 3 + ‖qHat‖ ^ 2 * ‖Function.uncurry r‖) := by
    nlinarith [sq_nonneg α, pow_nonneg hα.le 3]
  simpa only [add_div] using div_le_div_of_nonneg_right hnum (sq_nonneg T)

/-- Global quadratic increment bound $|G^{\mathrm{Bolt}_{\pi_0}(\hat Q)}_r - G^{\pi_0}_r| \le
C_2 (\lVert \hat Q \rVert^2 + \lVert \hat Q \rVert \lVert r \rVert) / T$ for all $T > 0$. -/
theorem abs_regularizedReturn_boltzmannPolicy_diff_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ C₂ ≥ 0, ∀ (T : ℝ), 0 < T → ∀ (r : S → A → ℝ) (qHat : S × A → ℝ),
      |regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T qHat) -
        regularizedReturn P ρ π₀ γ T r π₀| ≤
        C₂ * (‖qHat‖ ^ 2 + ‖qHat‖ * ‖Function.uncurry r‖) / T := by
  classical
  let α := (1 - γ)⁻¹
  have hα : 0 < α := inv_pos.mpr (sub_pos.mpr hγ₁)
  refine ⟨2 * α + 4 * α ^ 2, by positivity, fun T hT r qHat ↦ ?_⟩
  let π := boltzmannPolicy π₀ T qHat
  have hπ := isStochasticMatrix_boltzmannPolicy hπ₀ T qHat
  have hM₁ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  let ρS := stationaryStateMarginal ρ
  have hρS := isProbDist_stationaryStateMarginal hρ
  let δA : S → ℝ := fun s ↦ ∑ a : A, (π s a - π₀ s a) * advantageFunction P r γ π₀ (s, a)
  let K : S → ℝ := klPenalty π₀ T π
  have hA₀ := (norm_qValue_and_adv_le hP r hγ₀ hγ₁ hπ₀).2
  have hδA : ‖δA‖ ≤ 4 * α * ‖qHat‖ * ‖Function.uncurry r‖ / T :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ by
      rw [Real.norm_eq_abs]
      calc |∑ a : A, (π s a - π₀ s a) * advantageFunction P r γ π₀ (s, a)|
          ≤ (∑ a : A, |π s a - π₀ s a|) * ‖advantageFunction P r γ π₀‖ := by
            rw [Finset.sum_mul]
            exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using
                  norm_le_pi_norm (advantageFunction P r γ π₀) (s, a)) (abs_nonneg _)
        _ ≤ (2 * ‖qHat‖ / T) * (2 * α * ‖Function.uncurry r‖) :=
            mul_le_mul (sum_abs_boltzmannPolicy_sub_le hπ₀ hT qHat s) hA₀ (norm_nonneg _)
              (by positivity)
        _ = 4 * α * ‖qHat‖ * ‖Function.uncurry r‖ / T := by ring
  have hK_norm : ‖K‖ ≤ 2 * ‖qHat‖ ^ 2 / T :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (klPenalty_boltzmannPolicy_nonneg hπ₀ hT.le qHat s)]
      exact klPenalty_boltzmannPolicy_le hπ₀ hT qHat s
  have hK_cost : mdpPolicyCost (fun s' _ ↦ K s') π = K := by
    ext s; rw [mdpPolicyCost_apply, ← Finset.mul_sum, hπ.row_sum s, mul_one]
  have hsplit : regularizedReturn P ρ π₀ γ T r π - regularizedReturn P ρ π₀ γ T r π₀ =
      ρS ⬝ᵥ (valueFunction P r γ π - valueFunction P r γ π₀) -
        ρS ⬝ᵥ valueFunction P (fun s' _ ↦ K s') γ π := by
    rw [regularizedReturn_eq_sub hP ρ π₀ hγ₀ hγ₁ T r hπ, regularizedReturn_ref]
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ρS]; ring
  rw [hsplit]
  have hb1 : |ρS ⬝ᵥ (valueFunction P r γ π - valueFunction P r γ π₀)| ≤
      4 * α ^ 2 * (‖qHat‖ * ‖Function.uncurry r‖) / T := by
    rw [perf_diff_eq hP r hγ₀ hγ₁ hπ hπ₀]
    exact ((dotProduct_probDist_le hρS).trans
      (norm_inv_one_sub_smul_mulVec_le hM₁ hγ₀ hγ₁ δA)).trans
      ((mul_le_mul_of_nonneg_left hδA hα.le).trans_eq (by ring))
  have hb2 : |ρS ⬝ᵥ valueFunction P (fun s' _ ↦ K s') γ π| ≤ 2 * α * ‖qHat‖ ^ 2 / T := by
    rw [valueFunction_eq_inv_mulVec hP _ hγ₀ hγ₁ hπ, hK_cost]
    exact ((dotProduct_probDist_le hρS).trans
      (norm_inv_one_sub_smul_mulVec_le hM₁ hγ₀ hγ₁ K)).trans
      ((mul_le_mul_of_nonneg_left hK_norm hα.le).trans_eq (by ring))
  refine ((abs_sub _ _).trans (add_le_add hb1 hb2)).trans ?_
  have hnum : 4 * α ^ 2 * (‖qHat‖ * ‖Function.uncurry r‖) + 2 * α * ‖qHat‖ ^ 2 ≤
      (2 * α + 4 * α ^ 2) * (‖qHat‖ ^ 2 + ‖qHat‖ * ‖Function.uncurry r‖) := by
    nlinarith [sq_nonneg ‖qHat‖, mul_nonneg (norm_nonneg qHat) (norm_nonneg (Function.uncurry r)),
      sq_nonneg α]
  simpa only [add_div] using div_le_div_of_nonneg_right hnum hT.le

/-- Asymptotic regularized return expansion for Boltzmann policies:
$G^{\mathrm{Bolt}_{\pi_0}(\hat Q)}_r = G^{\pi_0}_r + \frac{1}{2T(1-\gamma)}(\lVert Q^{\pi_0}_r
\rVert_A^2 - \lVert \hat Q - Q^{\pi_0}_r \rVert_A^2) + O(1 / T^2)$ as $T \to \infty$. -/
theorem regularizedReturn_boltzmannPolicy_isBigO {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) (qHat : S × A → ℝ) :
    (fun T : ℝ ↦ regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T qHat) -
      (regularizedReturn P ρ π₀ γ T r π₀ +
        (1 / (2 * T * (1 - γ))) *
          (advNormSq ρ π₀ (qValue P r γ π₀) -
            advNormSq ρ π₀ (qHat - qValue P r γ π₀)))) =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  obtain ⟨C, _, hC⟩ := abs_regularizedReturn_boltzmannPolicy_sub_le hP hπ₀ hρ hstat hγ₀ hγ₁
  exact isBigO_inv_sq_of_bound (C * (‖qHat‖ ^ 3 + ‖qHat‖ ^ 2 * ‖Function.uncurry r‖))
    fun T hT ↦ hC T hT r qHat

end BoltzmannReturnExpansion

section SoftBellmanOptimality

variable {S A : Type*} [Fintype S] [Fintype A]

/-- $\pi_0$-tilted soft Bellman operator
$(\mathcal{T}_{\pi_0, T} v)(s) = T \log \sum_a \pi_0(a \mid s) \exp((r(s, a) + \gamma (P v)(s, a))
/ T)$. -/
noncomputable def tiltedSoftBellman (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  T * Real.log (∑ a : A, π₀ s a * Real.exp ((r s a + γ * ∑ s' : S, P s a s' * v s') / T))

/-- Definitional formula for `tiltedSoftBellman`. -/
lemma tiltedSoftBellman_def (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) (v : S → ℝ) :
    tiltedSoftBellman P π₀ r γ T v = fun s ↦
      T * Real.log (∑ a : A, π₀ s a * Real.exp ((r s a + γ * ∑ s' : S, P s a s' * v s') / T)) :=
  (rfl)

/-- Pointwise evaluation of `tiltedSoftBellman`. -/
@[simp, grind =]
lemma tiltedSoftBellman_apply (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) (v : S → ℝ) (s : S) :
    tiltedSoftBellman P π₀ r γ T v s =
      T * Real.log (∑ a : A, π₀ s a * Real.exp ((r s a + γ * ∑ s' : S, P s a s' * v s') / T)) :=
  (rfl)

/-- $\gamma$-contractivity of `tiltedSoftBellman` in the supremum norm for $T > 0$. -/
theorem contractingWith_tiltedSoftBellman {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) (r : S → A → ℝ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) :
    ContractingWith ⟨γ, hγ₀⟩ (tiltedSoftBellman P π₀ r γ T) := by
  refine ⟨hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ ?_⟩
  change dist (tiltedSoftBellman P π₀ r γ T v₁) (tiltedSoftBellman P π₀ r γ T v₂) ≤
    γ * dist v₁ v₂
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ ?_
  have hone : ∀ u₁ u₂ : S → ℝ, tiltedSoftBellman P π₀ r γ T u₁ s ≤
      tiltedSoftBellman P π₀ r γ T u₂ s + γ * dist u₁ u₂ := fun u₁ u₂ ↦ by
    let q₁ : S × A → ℝ := fun sa ↦ r sa.1 sa.2 + γ * ∑ s', P sa.1 sa.2 s' * u₁ s'
    let q₂ : S × A → ℝ := fun sa ↦ r sa.1 sa.2 + γ * ∑ s', P sa.1 sa.2 s' * u₂ s'
    have hq_le : ∀ a : A, q₁ (s, a) / T ≤ q₂ (s, a) / T + (γ * dist u₁ u₂) / T := fun a ↦ by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hT.le
      have hdiff : ∑ s' : S, P s a s' * u₁ s' - ∑ s' : S, P s a s' * u₂ s' ≤ dist u₁ u₂ := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ s' : S, (P s a s' * u₁ s' - P s a s' * u₂ s')
            ≤ ∑ s' : S, P s a s' * dist u₁ u₂ := Finset.sum_le_sum fun s' _ ↦ by
              rw [← mul_sub]
              exact mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (Real.dist_eq (u₁ s') (u₂ s') ▸ dist_le_pi_dist u₁ u₂ s'))
                (hP.nonneg s a s')
          _ = dist u₁ u₂ := by rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
      dsimp [q₁, q₂]; nlinarith
    have hsum_le : boltzmannPartition π₀ T q₁ s ≤
        boltzmannPartition π₀ T q₂ s * Real.exp ((γ * dist u₁ u₂) / T) := by
      rw [boltzmannPartition_apply, boltzmannPartition_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hq_le a)) (hπ₀.nonneg s a)
    have hZ₁ := boltzmannPartition_pos hπ₀ T q₁ s
    have hZ₂ := boltzmannPartition_pos hπ₀ T q₂ s
    have hlog := Real.log_le_log hZ₁ hsum_le
    rw [Real.log_mul hZ₂.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hB₁ : tiltedSoftBellman P π₀ r γ T u₁ s =
        T * Real.log (boltzmannPartition π₀ T q₁ s) := by
      simp only [tiltedSoftBellman_apply, boltzmannPartition_apply, q₁]
    have hB₂ : tiltedSoftBellman P π₀ r γ T u₂ s =
        T * Real.log (boltzmannPartition π₀ T q₂ s) := by
      simp only [tiltedSoftBellman_apply, boltzmannPartition_apply, q₂]
    rw [hB₁, hB₂]
    have hmul := mul_le_mul_of_nonneg_left hlog hT.le
    rw [mul_add, mul_div_cancel₀ _ hT.ne'] at hmul
    exact hmul
  rw [Real.dist_eq, abs_le]
  have hswap := hone v₂ v₁
  rw [dist_comm] at hswap
  exact ⟨by linarith, by linarith [hone v₁ v₂]⟩

/-- Unique fixed point $V^\star_T$ of `tiltedSoftBellman` when $0 \le \gamma < 1$ and $T > 0$. -/
noncomputable def tiltedSoftValue (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) : S → ℝ :=
  @dite _ (IsMDPTransitionKernel P ∧ IsStochasticMatrix π₀ ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < T)
    (Classical.propDecidable _)
    (fun h ↦ (contractingWith_tiltedSoftBellman h.1 h.2.1 r
      h.2.2.1 h.2.2.2.1 h.2.2.2.2).fixedPoint (tiltedSoftBellman P π₀ r γ T))
    (fun _ ↦ 0)

/-- Definitional formula for `tiltedSoftValue`. -/
lemma tiltedSoftValue_def (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ) (γ T : ℝ) :
    tiltedSoftValue P π₀ r γ T =
      @dite _ (IsMDPTransitionKernel P ∧ IsStochasticMatrix π₀ ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < T)
        (Classical.propDecidable _)
        (fun h ↦ (contractingWith_tiltedSoftBellman h.1 h.2.1 r
          h.2.2.1 h.2.2.2.1 h.2.2.2.2).fixedPoint (tiltedSoftBellman P π₀ r γ T))
        (fun _ ↦ 0) := (rfl)

private lemma tiltedSoftValue_eq_fixedPoint {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) (r : S → A → ℝ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) :
    tiltedSoftValue P π₀ r γ T =
      (contractingWith_tiltedSoftBellman hP hπ₀ r hγ₀ hγ₁ hT).fixedPoint
        (tiltedSoftBellman P π₀ r γ T) := by
  rw [tiltedSoftValue_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hP, hπ₀, hγ₀, hγ₁, hT⟩ h

/-- Soft optimal $Q$-function $Q^\star_T(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)
V^\star_T(s')$. -/
noncomputable def tiltedSoftQValue (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) (sa : S × A) : ℝ :=
  r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * tiltedSoftValue P π₀ r γ T s'

/-- Definitional formula for `tiltedSoftQValue`. -/
lemma tiltedSoftQValue_def (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ) (γ T : ℝ) :
    tiltedSoftQValue P π₀ r γ T = fun sa ↦
      r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * tiltedSoftValue P π₀ r γ T s' := (rfl)

/-- Pointwise evaluation of `tiltedSoftQValue`. -/
@[simp, grind =]
lemma tiltedSoftQValue_apply (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) (r : S → A → ℝ)
    (γ T : ℝ) (sa : S × A) :
    tiltedSoftQValue P π₀ r γ T sa =
      r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * tiltedSoftValue P π₀ r γ T s' := (rfl)

/-- `tiltedSoftValue` is the fixed point of `tiltedSoftBellman`. -/
theorem tiltedSoftBellman_tiltedSoftValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) (r : S → A → ℝ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) :
    tiltedSoftBellman P π₀ r γ T (tiltedSoftValue P π₀ r γ T) = tiltedSoftValue P π₀ r γ T := by
  rw [tiltedSoftValue_eq_fixedPoint hP hπ₀ r hγ₀ hγ₁ hT]
  exact (contractingWith_tiltedSoftBellman hP hπ₀ r hγ₀ hγ₁ hT).fixedPoint_isFixedPt

/-- Pointwise dominance $V^\pi_{\bar r}(s) \le V^\star_T(s)$ over ALL stochastic policies $\pi$. -/
theorem valueFunction_regularizedReward_le_tiltedSoftValue {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (hπ₀_pos : ∀ s a, 0 < π₀ s a) (r : S → A → ℝ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    valueFunction P (regularizedReward π₀ T r π) γ π s ≤ tiltedSoftValue P π₀ r γ T s := by
  let vStar := tiltedSoftValue P π₀ r γ T
  let vπ := valueFunction P (regularizedReward π₀ T r π) γ π
  have hfv : tiltedSoftBellman P π₀ r γ T vStar = vStar :=
    tiltedSoftBellman_tiltedSoftValue hP hπ₀ r hγ₀ hγ₁ hT
  have hbell_le : ∀ u : S, mdpPolicyBellmanOp P (regularizedReward π₀ T r π) γ π vStar u ≤
      vStar u := fun u ↦ by
    have hrew : mdpPolicyBellmanOp P (regularizedReward π₀ T r π) γ π vStar u =
        (∑ a : A, π u a * (r u a + γ * ∑ s' : S, P u a s' * vStar s')) -
          klPenalty π₀ T π u := by
      simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, regularizedReward_apply,
        mdpPolicyTransitionMatrix_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hπ.row_sum u, mul_one, mul_add, Finset.sum_add_distrib]
      have hcomm : γ * ∑ s' : S, (∑ a : A, P u a s' * π u a) * vStar s' =
          ∑ a : A, π u a * (γ * ∑ s' : S, P u a s' * vStar s') := by
        rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hcomm, show ∑ a : A, r u a * π u a = ∑ a : A, π u a * r u a from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
    rw [hrew, ← congrFun hfv u]
    exact gibbs_variational_le hπ₀ (hπ₀_pos u) hT hπ _
  let dPos : S → ℝ := fun u ↦ max 0 (vπ u - vStar u)
  have hd_le : ‖dPos‖ ≤ γ * ‖dPos‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg dPos))).mpr fun u ↦ by
      have h0 : 0 ≤ dPos u := le_max_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0, max_le_iff]
      refine ⟨mul_nonneg hγ₀ (norm_nonneg dPos), ?_⟩
      have hvπ_eq := congr_fun
        (mdpPolicyBellmanOp_mdpPolicyValue hP (regularizedReward π₀ T r π) hγ₀ hγ₁ hπ) u
      rw [← valueFunction_def] at hvπ_eq
      have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
      calc vπ u - vStar u
          ≤ mdpPolicyBellmanOp P (regularizedReward π₀ T r π) γ π vπ u -
              mdpPolicyBellmanOp P (regularizedReward π₀ T r π) γ π vStar u := by
            linarith [hvπ_eq, hbell_le u]
        _ = γ * ∑ s' : S, mdpPolicyTransitionMatrix P π u s' * (vπ s' - vStar s') := by
            simp only [mdpPolicyBellmanOp_apply]
            have hsub : (∑ s' : S, mdpPolicyTransitionMatrix P π u s' * vπ s') -
                (∑ s' : S, mdpPolicyTransitionMatrix P π u s' * vStar s') =
                ∑ s' : S, mdpPolicyTransitionMatrix P π u s' * (vπ s' - vStar s') := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
            rw [← hsub]; ring
        _ ≤ γ * ∑ s' : S, mdpPolicyTransitionMatrix P π u s' * ‖dPos‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ ?_) hγ₀
            refine mul_le_mul_of_nonneg_left ?_ (hM.nonneg u s')
            have hd_nonneg : 0 ≤ dPos s' := le_max_left (0 : ℝ) _
            have hd_norm : dPos s' ≤ ‖dPos‖ := by
              have hn := norm_le_pi_norm dPos s'
              rwa [Real.norm_eq_abs, abs_of_nonneg hd_nonneg] at hn
            exact (le_max_right (0 : ℝ) _).trans hd_norm
        _ = γ * ‖dPos‖ := by rw [← Finset.sum_mul, hM.row_sum u, one_mul]
  have hd0 : ‖dPos‖ = 0 := by nlinarith [norm_nonneg dPos]
  have hs0 : dPos s = 0 := by
    have := norm_eq_zero.mp hd0; exact congrFun this s
  have : vπ s - vStar s ≤ dPos s := le_max_right _ _
  linarith

/-- Attainment $V^{\pi^\star_T}_{\bar r} = V^\star_T$ at
$\pi^\star_T = \mathrm{Bolt}_{\pi_0}(Q^\star_T)$. -/
theorem valueFunction_regularizedReward_boltzmann_tiltedSoftQValue {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (r : S → A → ℝ) {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) :
    valueFunction P (regularizedReward π₀ T r (boltzmannPolicy π₀ T (tiltedSoftQValue P π₀ r γ T)))
      γ (boltzmannPolicy π₀ T (tiltedSoftQValue P π₀ r γ T)) =
      tiltedSoftValue P π₀ r γ T := by
  let qStar := tiltedSoftQValue P π₀ r γ T
  let πStar := boltzmannPolicy π₀ T qStar
  have hπStar := isStochasticMatrix_boltzmannPolicy hπ₀ T qStar
  have hfv := tiltedSoftBellman_tiltedSoftValue hP hπ₀ r hγ₀ hγ₁ hT
  rw [valueFunction_def]
  symm
  refine eq_mdpPolicyValue_of_fixedPt hP _ hγ₀ hγ₁ hπStar ?_
  ext s
  have hrew : mdpPolicyBellmanOp P (regularizedReward π₀ T r πStar) γ πStar
      (tiltedSoftValue P π₀ r γ T) s =
      (∑ a : A, πStar s a * qStar (s, a)) - klPenalty π₀ T πStar s := by
    simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, regularizedReward_apply,
      mdpPolicyTransitionMatrix_apply, qStar, tiltedSoftQValue_apply, sub_mul,
      Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
    have hKsum : ∑ a : A, klPenalty π₀ T πStar s * πStar s a = klPenalty π₀ T πStar s := by
      rw [← Finset.mul_sum, hπStar.row_sum s, mul_one]
    have hcomm : γ * ∑ s' : S, (∑ a : A, P s a s' * πStar s a) *
          tiltedSoftValue P π₀ r γ T s' =
        ∑ a : A, πStar s a * (γ * ∑ s' : S, P s a s' * tiltedSoftValue P π₀ r γ T s') := by
      rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    have hrcomm : ∑ a : A, r s a * πStar s a = ∑ a : A, πStar s a * r s a :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hB : T * Real.log (boltzmannPartition π₀ T qStar s) =
      tiltedSoftBellman P π₀ r γ T (tiltedSoftValue P π₀ r γ T) s := by
    simp only [boltzmannPartition_apply, tiltedSoftBellman_apply, qStar, tiltedSoftQValue_apply]
  rw [hrew, gibbs_variational_boltzmannPolicy hπ₀ hT qStar s, hB]
  exact congrFun hfv s

/-- Existence of an exact regularized-optimal stochastic policy for any $T > 0$. -/
theorem exists_isRegularizedOptimal {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) (r : S → A → ℝ) :
    ∃ πStar : Matrix S A ℝ, IsRegularizedOptimal P ρ π₀ γ T r πStar := by
  let πStar := boltzmannPolicy π₀ T (tiltedSoftQValue P π₀ r γ T)
  have hπ₀_pos : ∀ s a, 0 < π₀ s a :=
    policy_pos_of_stationaryDist_pos hπ₀ hstat hρ.nonneg hρ_pos
  have hρS := isProbDist_stationaryStateMarginal hρ
  refine ⟨πStar, isRegularizedOptimal_iff.mpr
    ⟨hγ₀, hγ₁, hT.le, isStochasticMatrix_boltzmannPolicy hπ₀ T _,
      fun _ s a h0 ↦ absurd h0 (hπ₀_pos s a).ne', fun π' hπ' _ ↦ ?_⟩⟩
  rw [regularizedReturn_def, regularizedReturn_def,
    valueFunction_regularizedReward_boltzmann_tiltedSoftQValue hP hπ₀ r hγ₀ hγ₁ hT]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (valueFunction_regularizedReward_le_tiltedSoftValue hP hπ₀ hπ₀_pos r hγ₀ hγ₁ hT hπ' s)
    (hρS.nonneg s)

/-- The range of `regularizedReturn` over all stochastic policies is bounded above for $T > 0$. -/
theorem bddAbove_regularizedReturn_range {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) (r : S → A → ℝ) :
    BddAbove {G : ℝ | ∃ π, IsStochasticMatrix π ∧ G = regularizedReturn P ρ π₀ γ T r π} := by
  obtain ⟨πStar, hStar⟩ := exists_isRegularizedOptimal hP hπ₀ hρ hρ_pos hstat hγ₀ hγ₁ hT r
  obtain ⟨_, _, _, _, _, hopt⟩ := isRegularizedOptimal_iff.mp hStar
  have hπ₀_pos : ∀ s a, 0 < π₀ s a :=
    policy_pos_of_stationaryDist_pos hπ₀ hstat hρ.nonneg hρ_pos
  exact ⟨regularizedReturn P ρ π₀ γ T r πStar, by
    rintro _ ⟨π, hπ, rfl⟩
    exact hopt π hπ (fun _ s a h0 ↦ absurd h0 (hπ₀_pos s a).ne')⟩

private lemma norm_tiltedSoftQValue_sub_qValue_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (r : S → A → ℝ) {γ T : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : 0 < T) :
    ‖tiltedSoftQValue P π₀ r γ T - qValue P r γ π₀‖ ≤
      (1 / 2) * γ * (1 - γ)⁻¹ * ‖qValue P r γ π₀‖ ^ 2 / T := by
  let v₀ := valueFunction P r γ π₀
  let Q₀ := qValue P r γ π₀
  let hC := contractingWith_tiltedSoftBellman hP hπ₀ r hγ₀ hγ₁ hT
  have hfv : tiltedSoftValue P π₀ r γ T = hC.fixedPoint (tiltedSoftBellman P π₀ r γ T) :=
    tiltedSoftValue_eq_fixedPoint hP hπ₀ r hγ₀ hγ₁ hT
  have hres : dist v₀ (tiltedSoftBellman P π₀ r γ T v₀) ≤ (1 / 2) * ‖Q₀‖ ^ 2 / T :=
    (dist_pi_le_iff (by positivity)).mpr fun s ↦ by
      rw [dist_comm, Real.dist_eq]
      have hv₀ : v₀ s = policyAvg π₀ Q₀ s := by
        rw [policyAvg_def]
        exact valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ₀ s
      have hB : tiltedSoftBellman P π₀ r γ T v₀ s =
          T * Real.log (boltzmannPartition π₀ T Q₀ s) := by
        simp only [tiltedSoftBellman_apply, boltzmannPartition_apply, Q₀, qValue_apply, v₀]
      rw [hB, hv₀]
      refine (abs_mul_log_boltzmannPartition_sub_policyAvg_le hπ₀ hT Q₀ s).trans ?_
      have hns : ‖fun b : A ↦ Q₀ (s, b)‖ ≤ ‖Q₀‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg Q₀)).mpr fun b ↦ norm_le_pi_norm Q₀ (s, b)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hns 2
      exact div_le_div_of_nonneg_right (by linarith) hT.le
  have hdist_v : ‖tiltedSoftValue P π₀ r γ T - v₀‖ ≤
      (1 - γ)⁻¹ * ((1 / 2) * ‖Q₀‖ ^ 2 / T) := by
    rw [hfv, ← dist_eq_norm, dist_comm]
    have hap := hC.apriori_dist_iterate_fixedPoint_le v₀ 0
    simp only [Function.iterate_zero_apply, pow_zero, mul_one] at hap
    refine hap.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, tiltedSoftQValue_apply, qValue_apply]
  have hsub : r s a + γ * ∑ s' : S, P s a s' * tiltedSoftValue P π₀ r γ T s' -
      (r s a + γ * ∑ s' : S, P s a s' * v₀ s') =
      γ * ∑ s' : S, P s a s' * (tiltedSoftValue P π₀ r γ T s' - v₀ s') := by
    have hd : (∑ s' : S, P s a s' * tiltedSoftValue P π₀ r γ T s') -
        (∑ s' : S, P s a s' * v₀ s') =
        ∑ s' : S, P s a s' * (tiltedSoftValue P π₀ r γ T s' - v₀ s') := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
    rw [← hd]; ring
  rw [hsub, abs_mul, abs_of_nonneg hγ₀]
  have hsum : |∑ s' : S, P s a s' * (tiltedSoftValue P π₀ r γ T s' - v₀ s')| ≤
      ‖tiltedSoftValue P π₀ r γ T - v₀‖ := by
    calc |∑ s' : S, P s a s' * (tiltedSoftValue P π₀ r γ T s' - v₀ s')|
        ≤ ∑ s' : S, P s a s' * ‖tiltedSoftValue P π₀ r γ T - v₀‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (hP.nonneg s a s')]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using
                norm_le_pi_norm (tiltedSoftValue P π₀ r γ T - v₀) s')
              (hP.nonneg s a s')
      _ = ‖tiltedSoftValue P π₀ r γ T - v₀‖ := by
          rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
  exact (mul_le_mul_of_nonneg_left (hsum.trans hdist_v) hγ₀).trans_eq (by ring)

/-- Quantitative $O(1 / T^2)$ approximate optimality of $\mathrm{Bolt}_{\pi_0}(Q^{\pi_0}_r)$ over
ALL stochastic policies $\pi$. -/
theorem forall_stochastic_regularizedReturn_le_boltzmann_qValue {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) (hρ_pos : ∀ sa, 0 < ρ sa)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) :
    ∃ C ≥ 0, ∀ᶠ T : ℝ in atTop, ∀ π : Matrix S A ℝ, IsStochasticMatrix π →
      regularizedReturn P ρ π₀ γ T r π ≤
        regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T (qValue P r γ π₀)) + C / T ^ 2 := by
  obtain ⟨C₀, hC₀, hrem⟩ := abs_regularizedReturn_boltzmannPolicy_sub_le hP hπ₀ hρ hstat hγ₀ hγ₁
  let Q₀ := qValue P r γ π₀
  let KQ := (1 / 2) * γ * (1 - γ)⁻¹ * ‖Q₀‖ ^ 2
  have hKQ : 0 ≤ KQ := by positivity
  let M := ‖Q₀‖ + KQ
  let C := C₀ * (M ^ 3 + M ^ 2 * ‖Function.uncurry r‖) +
    C₀ * (‖Q₀‖ ^ 3 + ‖Q₀‖ ^ 2 * ‖Function.uncurry r‖)
  refine ⟨C, by positivity, Filter.eventually_atTop.mpr ⟨1, fun T hT1 π hπ ↦ ?_⟩⟩
  have hT : 0 < T := by linarith
  let qStar := tiltedSoftQValue P π₀ r γ T
  let πStar := boltzmannPolicy π₀ T qStar
  have hπ₀_pos : ∀ s a, 0 < π₀ s a :=
    policy_pos_of_stationaryDist_pos hπ₀ hstat hρ.nonneg hρ_pos
  have hρS := isProbDist_stationaryStateMarginal hρ
  have hopt_π : regularizedReturn P ρ π₀ γ T r π ≤ regularizedReturn P ρ π₀ γ T r πStar := by
    rw [regularizedReturn_def, regularizedReturn_def,
      valueFunction_regularizedReward_boltzmann_tiltedSoftQValue hP hπ₀ r hγ₀ hγ₁ hT]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (valueFunction_regularizedReward_le_tiltedSoftValue hP hπ₀ hπ₀_pos r hγ₀ hγ₁ hT hπ s)
      (hρS.nonneg s)
  have hq_diff : ‖qStar - Q₀‖ ≤ KQ := by
    refine (norm_tiltedSoftQValue_sub_qValue_le hP hπ₀ r hγ₀ hγ₁ hT).trans ?_
    exact (div_le_self hKQ hT1)
  have hqStar_le : ‖qStar‖ ≤ M := by
    calc ‖qStar‖ = ‖Q₀ + (qStar - Q₀)‖ := by abel_nf
      _ ≤ ‖Q₀‖ + ‖qStar - Q₀‖ := norm_add_le _ _
      _ ≤ ‖Q₀‖ + KQ := add_le_add_right hq_diff _
  have h1 := (abs_le.mp (hrem T hT r qStar)).2
  have h2 := (abs_le.mp (hrem T hT r Q₀)).1
  have hadv0 : advNormSq ρ π₀ (Q₀ - Q₀) = 0 := by
    simp [sub_self, advNormSq_def, l2RhoNormSq_def, advProjDiff_def, policyAvg_def]
  have hadv_nonneg : 0 ≤ (1 / (2 * T * (1 - γ))) * advNormSq ρ π₀ (qStar - Q₀) :=
    mul_nonneg (by have := sub_pos.mpr hγ₁; positivity) (advNormSq_nonneg hρ.nonneg π₀ _)
  have hM_mono : C₀ * (‖qStar‖ ^ 3 + ‖qStar‖ ^ 2 * ‖Function.uncurry r‖) ≤
      C₀ * (M ^ 3 + M ^ 2 * ‖Function.uncurry r‖) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₀
    · exact pow_le_pow_left₀ (norm_nonneg _) hqStar_le 3
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hqStar_le 2)
        (norm_nonneg _)
  have hstep1 : regularizedReturn P ρ π₀ γ T r πStar ≤
      regularizedReturn P ρ π₀ γ T r π₀ + (1 / (2 * T * (1 - γ))) * advNormSq ρ π₀ Q₀ +
        C₀ * (M ^ 3 + M ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by
    have hm := div_le_div_of_nonneg_right hM_mono (sq_nonneg T)
    linarith [h1, hadv_nonneg, hm]
  have hstep2 : regularizedReturn P ρ π₀ γ T r π₀ +
      (1 / (2 * T * (1 - γ))) * advNormSq ρ π₀ Q₀ ≤
      regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T Q₀) +
        C₀ * (‖Q₀‖ ^ 3 + ‖Q₀‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := by
    rw [hadv0, sub_zero] at h2; linarith
  have hC_split : C / T ^ 2 = C₀ * (M ^ 3 + M ^ 2 * ‖Function.uncurry r‖) / T ^ 2 +
      C₀ * (‖Q₀‖ ^ 3 + ‖Q₀‖ ^ 2 * ‖Function.uncurry r‖) / T ^ 2 := add_div _ _ _
  linarith [hopt_π, hstep1, hstep2, hC_split]

/-- Regularized optimality gap of $\mathrm{Bolt}_{\pi_0}(Q^{\pi_0}_r)$ over ALL stochastic policies
is $O(1 / T^2)$ as $T \to \infty$. -/
theorem regularizedOptGap_boltzmannPolicy_qValue_isBigO {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) (hρ_pos : ∀ sa, 0 < ρ sa)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) :
    (fun T : ℝ ↦
      sSup {G : ℝ | ∃ π, IsStochasticMatrix π ∧ G = regularizedReturn P ρ π₀ γ T r π} -
        regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T (qValue P r γ π₀)))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  obtain ⟨C, hC, hev⟩ :=
    forall_stochastic_regularizedReturn_le_boltzmann_qValue hP hπ₀ hρ hρ_pos hstat hγ₀ hγ₁ r
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with T hT_bound hT1
  have hT : 0 < T := by linarith
  let S_T := {G : ℝ | ∃ π, IsStochasticMatrix π ∧ G = regularizedReturn P ρ π₀ γ T r π}
  have hmem : regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T (qValue P r γ π₀)) ∈ S_T :=
    ⟨_, isStochasticMatrix_boltzmannPolicy hπ₀ T _, rfl⟩
  have hbdd : BddAbove S_T := bddAbove_regularizedReturn_range hP hπ₀ hρ hρ_pos hstat hγ₀ hγ₁ hT r
  have hge : 0 ≤ sSup S_T -
      regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T (qValue P r γ π₀)) :=
    sub_nonneg.mpr (le_csSup hbdd hmem)
  have hle : sSup S_T ≤
      regularizedReturn P ρ π₀ γ T r (boltzmannPolicy π₀ T (qValue P r γ π₀)) + C / T ^ 2 :=
    csSup_le ⟨_, hmem⟩ (by rintro _ ⟨π, hπ, rfl⟩; exact hT_bound π hπ)
  rw [Real.norm_eq_abs, abs_of_nonneg hge, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg T)), ← div_eq_mul_one_div]
  linarith

end SoftBellmanOptimality

end Papers.arxiv_2502_10790
