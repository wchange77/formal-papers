module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08471.Defs
public import Papers.arxiv_2111_08471.DigraphLaplacian
public import Papers.arxiv_2111_08471.ProblemAndEquilibrium

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Estimator Convergence, Weighted Invariant, and Lyapunov Matrix Bounds (`arXiv:2111.08471v1`)

Shared analytical foundations under standard Lean axioms for the state-feedback and
observer-based output-feedback controllers of Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang,
*Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `dotProduct_self_nonneg`, `z_sol_eq_exp_neg_outLaplacian`,
  `exists_pos_le_exp_neg_outLaplacian_diag`,
  `inv_exp_neg_outLaplacian_diag_sub_inv_r_exp_converges`: Closed-form solution `z(t) = exp(-t L)`
  of `(6d)` / `(29)`, uniform positive diagonal lower bound, and exponential convergence
  `Z_N(t)⁻¹ → R⁻¹`.
* `sum_leftEigenvector_smul_v_eq_of_init`, `sum_leftEigenvector_smul_v_eq_zero`: Conservation of
  the weighted zero-sum invariant `∑ i, r_i v_i(t) = 0`.
* `exists_posDef_lyapunov_neg_one`, `posDef_rayleigh_bounds`, `frobNormSq`,
  `dotProduct_mulVec_le_frobNormSq`, `transpose_mulVec_bound_to_mulVec_bound`: Continuous-time
  Lyapunov matrix `P` solving `Mᵀ P + P M = -I` for Hurwitz `M`, Rayleigh bounds, and Frobenius
  operator-norm bounds.
* `eucNorm_stackVec_sq`, `eucNorm_stackProd_sq`, `agentOutput_sub_replicateOut_sq`,
  `mulVec_sub_norm_le`, `grad_ofLp_lip`, `laplacian_diff_bound`: Shared norm and global Lipschitz
  estimates for the state-feedback and output-feedback ODE vector fields.

## Source correspondence

* Section III-A (`arXiv.tex:258-264`, `316`, `404`, `429-436`) and Appendix (`arXiv.tex:855-860`).

## Formalization Notes

* None in these analytical prerequisites.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section EstimatorConvergence

/-- Nonnegativity of the self dot product `x ⬝ᵥ x`. -/
theorem dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Row-wise action of `-A.outLaplacian` on a matrix `Matrix.of M`. -/
theorem neg_outLaplacian_mul_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (M : Fin N → Fin N → ℝ) (i : Fin N) :
    ((-A.outLaplacian) * Matrix.of M) i = -∑ j : Fin N, A i j • (M i - M j) := by
  ext k; rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Pi.neg_apply]; congr 1
  simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simpa [Matrix.mulVec, dotProduct] using Matrix.outLaplacian_mulVec_apply A (fun j ↦ M j k) i

private lemma const_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_deriv : ∀ t ∈ Ici a, HasDerivWithinAt f 0 (Ici a) t) {t : ℝ} (ht : a ≤ t) :
    f t = f a := by
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := a) (lam := 0) hf_cont
    (fun s hs ↦ (hf_deriv s hs).mono (Ici_subset_Ici.mpr hs)) (fun _ _ ↦ by simp) ht
  have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := a) (lam := 0) hf_cont.neg
    (fun s hs ↦ ((hf_deriv s hs).neg).mono (Ici_subset_Ici.mpr hs)) (fun _ _ ↦ by simp) ht
  simp only [Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2; linarith

/-- Closed-form solution of `(6d)` / `(29)` on `[0, ∞)`: `z(t) = exp (-t A.outLaplacian)`. -/
theorem z_sol_eq_exp_neg_outLaplacian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → Fin N → ℝ}
    (z_cont : ContinuousOn z (Ici 0))
    (z_init : ∀ i j : Fin N, z 0 i j = if i = j then 1 else 0)
    (z_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ z s i) (-∑ j : Fin N, A i j • (z t i - z t j)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), ∀ i j : Fin N, z t i j = NormedSpace.exp (t • (-A.outLaplacian)) i j := by
  let Q : Matrix (Fin N) (Fin N) ℝ := -A.outLaplacian
  have hz0 : Matrix.of (z 0) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; rw [Matrix.of_apply, z_init, Matrix.one_apply]
  have hw_eq : ∀ t ≥ (0 : ℝ), ∀ i j : Fin N,
      (NormedSpace.exp ((-t) • Q) * Matrix.of (z t)) i j =
        (1 : Matrix (Fin N) (Fin N) ℝ) i j := fun t ht i j ↦ by
    let w : ℝ → ℝ := fun s ↦ ∑ k : Fin N, NormedSpace.exp ((-s) • Q) i k * z s k j
    have hw_cont : ContinuousOn w (Ici 0) := continuousOn_finsetSum Finset.univ fun k _ ↦
      (((Matrix.continuous_exp_smul Q).comp continuous_neg).matrix_elem i k).continuousOn.mul
        ((continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn z_cont))
    have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w 0 (Ici 0) s := fun s hs ↦ by
      have hterm : ∀ k : Fin N,
          HasDerivWithinAt (fun u ↦ NormedSpace.exp ((-u) • Q) i k * z u k j)
            (-(NormedSpace.exp ((-s) • Q) * Q) i k * z s k j +
              NormedSpace.exp ((-s) • Q) i k * (Q * Matrix.of (z s)) k j) (Ici 0) s := fun k ↦ by
        have hd_exp : HasDerivWithinAt (fun u ↦ NormedSpace.exp ((-u) • Q) i k)
            (-(NormedSpace.exp ((-s) • Q) * Q) i k) (Ici 0) s := by
          have h1 :=
            (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul (-Q) s)) i)) k
          rw [show (fun u : ℝ ↦ NormedSpace.exp ((-u) • Q) i k) =
              fun u ↦ NormedSpace.exp (u • (-Q)) i k from
                funext fun u ↦ by rw [neg_smul, ← smul_neg]]
          exact (h1.congr_deriv (by rw [neg_smul, ← smul_neg, Matrix.mul_neg,
            Matrix.neg_apply])).hasDerivWithinAt
        exact hd_exp.mul ((hasDerivWithinAt_pi.mp (z_deriv s hs k) j).congr_deriv
          (congrFun (neg_outLaplacian_mul_apply A (z s) k) j).symm)
      refine (HasDerivWithinAt.fun_sum fun k _ ↦ hterm k).congr_deriv ?_
      simp_rw [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply,
        Matrix.of_apply]
      change -((NormedSpace.exp ((-s) • Q) * Q * Matrix.of (z s)) i j) +
        (NormedSpace.exp ((-s) • Q) * (Q * Matrix.of (z s))) i j = 0
      rw [Matrix.mul_assoc, neg_add_cancel]
    have hconst := const_of_hasDerivWithinAt_zero_Ici hw_cont hw_deriv ht
    have hw_t : w t = (NormedSpace.exp ((-t) • Q) * Matrix.of (z t)) i j := by
      simp [w, Matrix.mul_apply, Matrix.of_apply]
    have hw_0 : w 0 = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      have h0 : w 0 = (NormedSpace.exp ((0 : ℝ) • Q) * Matrix.of (z 0)) i j := by
        simp [w, Matrix.mul_apply, Matrix.of_apply]
      rw [h0, zero_smul, NormedSpace.exp_zero, hz0, Matrix.one_mul]
    rw [← hw_t, hconst, hw_0]
  intro t ht i j
  have hmul : NormedSpace.exp ((-t) • Q) * Matrix.of (z t) = 1 := by ext a b; exact hw_eq t ht a b
  have hinv : NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q) = 1 := by
    rw [← Matrix.exp_add_smul Q t (-t), add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hzt : Matrix.of (z t) = NormedSpace.exp (t • Q) := by
    rw [← Matrix.one_mul (Matrix.of (z t)), ← hinv, Matrix.mul_assoc, hmul, Matrix.mul_one]
  exact (Matrix.of_apply (z t) i j).symm.trans (congrArg (fun M : Matrix _ _ ℝ ↦ M i j) hzt)

/-- Under `AssumpGraph A`, the diagonal entries of `exp (-t A.outLaplacian)` have a uniform
strictly positive lower bound on `[0, ∞)`. -/
theorem exists_pos_le_exp_neg_outLaplacian_diag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) :
    ∃ zMin > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      zMin ≤ NormedSpace.exp (t • (-A.outLaplacian)) i i := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  let r := leftEigenvector A
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrMin : 0 < rMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ leftEigenvector_pos hG i
  obtain ⟨C, -, α, hα, hconv⟩ := exp_neg_outLaplacian_exp_converges hG
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).const_mul C
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hrMin)))
  let φ : ℝ → ℝ := fun t ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ NormedSpace.exp (t • (-A.outLaplacian)) i i
  have hφ_cont : Continuous φ := by
    rw [show φ = Finset.univ.inf' Finset.univ_nonempty
        fun i t ↦ NormedSpace.exp (t • (-A.outLaplacian)) i i by ext t; simp [φ]]
    exact Continuous.finset_inf' Finset.univ_nonempty
      fun i _ ↦ (Matrix.continuous_exp_smul (-A.outLaplacian)).matrix_elem i i
  obtain ⟨tMin, htMin_mem, htMin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_max_right T₀ 0)) hφ_cont.continuousOn
  have hφ_pos : 0 < φ tMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ exp_neg_outLaplacian_diag_pos hG htMin_mem.1 i
  refine ⟨min (φ tMin) (rMin / 2), lt_min hφ_pos (half_pos hrMin), fun t ht i ↦ ?_⟩
  rcases le_total t (max T₀ 0) with ht_le | ht_ge
  · exact (min_le_left _ _).trans ((htMin ⟨ht, ht_le⟩).trans (Finset.inf'_le _ (Finset.mem_univ i)))
  · have hri := Finset.inf'_le r (Finset.mem_univ i)
    have habs := (hconv ht i i).trans_lt (hT₀ t ((le_max_left T₀ 0).trans ht_ge))
    exact (min_le_right _ _).trans (by linarith [(abs_sub_le_iff.mp habs.le).2])

/-- Under `AssumpGraph A`, `(z_i^i(t))⁻¹` converges exponentially fast to `(r_i)⁻¹` on `[0, ∞)`. -/
theorem inv_exp_neg_outLaplacian_diag_sub_inv_r_exp_converges {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A) :
    ∃ C_Z > (0 : ℝ), ∃ α_Z > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      |(NormedSpace.exp (t • (-A.outLaplacian)) i i)⁻¹ - (leftEigenvector A i)⁻¹| ≤
        C_Z * Real.exp (-α_Z * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  obtain ⟨zMin, hzMin, hz_ge⟩ := exists_pos_le_exp_neg_outLaplacian_diag hG
  obtain ⟨C, hC, α, hα, hconv⟩ := exp_neg_outLaplacian_exp_converges hG
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (leftEigenvector A)
  have hrMin : 0 < rMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ leftEigenvector_pos hG i
  refine ⟨C / (zMin * rMin), by positivity, α, hα, fun t ht i ↦ ?_⟩
  let a := NormedSpace.exp (t • (-A.outLaplacian)) i i; let b := leftEigenvector A i
  have ha : zMin ≤ a := hz_ge t ht i
  have hb : rMin ≤ b := Finset.inf'_le (leftEigenvector A) (Finset.mem_univ i)
  have ha_pos : 0 < a := hzMin.trans_le ha; have hb_pos : 0 < b := hrMin.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha_pos.ne', hb_pos.ne'], abs_div,
    abs_of_pos (mul_pos ha_pos hb_pos), abs_sub_comm]
  calc |a - b| / (a * b) ≤ (C * Real.exp (-α * t)) / (a * b) :=
        div_le_div_of_nonneg_right (hconv ht i i) (mul_pos ha_pos hb_pos).le
    _ ≤ (C * Real.exp (-α * t)) / (zMin * rMin) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hzMin hrMin)
          (mul_le_mul ha hb hrMin.le ha_pos.le)
    _ = (C / (zMin * rMin)) * Real.exp (-α * t) := by ring

end EstimatorConvergence

section WeightedZeroSumInvariant

/-- Conservation of the weighted zero-sum invariant `∑ i, r_i v_i(t) = 0` on `[t₀, ∞)` whenever
`∑ i, r_i v_i(t₀) = 0`. -/
theorem sum_leftEigenvector_smul_v_eq_of_init {N q : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) {t₀ γ₁ : ℝ} {v y : ℝ → Fin N → Fin q → ℝ}
    (hv_init : ∑ i : Fin N, leftEigenvector A i • v t₀ i = 0)
    (hv_deriv : ∀ t ∈ Ici t₀, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ v s i)
        (γ₁ • ∑ j : Fin N, A i j • (y t i - y t j)) (Ici t₀) t) :
    ∀ t ≥ t₀, ∑ i : Fin N, leftEigenvector A i • v t i = 0 := by
  let r := leftEigenvector A
  have hr_left := leftEigenvector_vecMul_outLaplacian hG
  intro t ht; ext k
  let S : ℝ → ℝ := fun s ↦ ∑ i : Fin N, r i * v s i k
  have hS_cont : ContinuousOn S (Ici t₀) := continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_const.mul fun s hs ↦
      ((hasDerivWithinAt_pi.mp (hv_deriv s hs i)) k).continuousWithinAt
  have hS_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt S 0 (Ici t₀) s := fun s hs ↦ by
    have hterm : ∀ i : Fin N, HasDerivWithinAt (fun u ↦ r i * v u i k)
        (r i * (γ₁ * ∑ j, A i j * (y s i k - y s j k))) (Ici t₀) s := fun i ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply] using
        ((hasDerivWithinAt_pi.mp (hv_deriv s hs i)) k).const_mul (r i)
    refine (HasDerivWithinAt.fun_sum fun i _ ↦ hterm i).congr_deriv ?_
    have hrow : ∀ i, (∑ j, A i j * (y s i k - y s j k)) =
        (A.outLaplacian *ᵥ fun j ↦ y s j k) i := fun i ↦ by simp [Matrix.outLaplacian_mulVec_apply]
    simp_rw [hrow, show ∀ i, r i * (γ₁ * (A.outLaplacian *ᵥ fun j ↦ y s j k) i) =
        γ₁ * (r i * (A.outLaplacian *ᵥ fun j ↦ y s j k) i) from fun i ↦ by ring, ← Finset.mul_sum]
    have hdot : r ⬝ᵥ (A.outLaplacian *ᵥ fun j ↦ y s j k) = 0 := by
      rw [Matrix.dotProduct_mulVec, hr_left, zero_dotProduct]
    change γ₁ * (r ⬝ᵥ (A.outLaplacian *ᵥ fun j ↦ y s j k)) = 0; rw [hdot, mul_zero]
  have hconst := const_of_hasDerivWithinAt_zero_Ici hS_cont hS_deriv ht
  simpa only [S, r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    hconst.trans (by simpa only [S, r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun hv_init k)

/-- Conservation of the weighted zero-sum invariant `∑ i, r_i v_i(t) = 0` on `[0, ∞)` when
`v_i(0) = 0` (`arXiv.tex:316, 404`). -/
theorem sum_leftEigenvector_smul_v_eq_zero {N q : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) {γ₁ : ℝ} {v y : ℝ → Fin N → Fin q → ℝ}
    (v_init : ∀ i : Fin N, v 0 i = 0)
    (v_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ v s i)
        (γ₁ • ∑ j : Fin N, A i j • (y t i - y t j)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), ∑ i : Fin N, leftEigenvector A i • v t i = 0 :=
  sum_leftEigenvector_smul_v_eq_of_init hG
    (Finset.sum_eq_zero fun i _ ↦ by simp [v_init i]) v_deriv

end WeightedZeroSumInvariant

section HurwitzLyapunovAndRayleigh

/-- For any Hurwitz-stable matrix `M`, there exists a positive definite matrix `P` solving the
continuous Lyapunov equation `Mᵀ P + P M = -I`. -/
theorem exists_posDef_lyapunov_neg_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHurwitzStable) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosDef ∧ Mᵀ * P + P * M = -1 := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  refine ⟨Matrix.infiniteControllabilityGramian Mᵀ I, ?_, ?_⟩
  · refine hM.transpose.posDef_infiniteControllabilityGramian ?_
    exact Matrix.isControllable_iff_forall_exists_control_zero.mpr
      fun x ↦ ⟨1, fun _ ↦ x, by simp [I]⟩
  · simpa [I, Matrix.transpose_transpose, Matrix.mul_one] using
      hM.transpose.mul_infiniteControllabilityGramian_add_mul_transpose I

/-- Uniform positive Rayleigh quotient bounds for any positive definite matrix `P` over `Fin d`. -/
theorem posDef_rayleigh_bounds {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ μ_min > (0 : ℝ), ∃ μ_max > (0 : ℝ), ∀ v : Fin d → ℝ,
      μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ μ_max * (v ⬝ᵥ v) := by
  by_cases hd : 0 < d
  · let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have h1 : ∑ x : Fin d, ‖(Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) x‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩ (fun _ _ hb ↦ by simp [hb]) (by simp)]; simp
      simpa [e₀] using h1
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (P *ᵥ u.ofLp)
    have hq_cont : Continuous q := Continuous.dotProduct (PiLp.continuous_ofLp 2 _)
      (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
    obtain ⟨uMin, huMin_m, huMin⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn ⟨e₀, he₀⟩ hq_cont.continuousOn
    obtain ⟨uMax, huMax_m, huMax⟩ :=
      (isCompact_sphere 0 1).exists_isMaxOn ⟨e₀, he₀⟩ hq_cont.continuousOn
    have huMin_ne : uMin.ofLp ≠ 0 := fun h0 ↦ by
      have hn : ‖uMin‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huMin_m
      have hu0 : uMin = 0 := by ext i; exact congrFun h0 i
      simp [hu0] at hn
    have hμMin : 0 < q uMin := by
      simpa only [q, star_trivial] using hP.dotProduct_mulVec_pos huMin_ne
    refine ⟨q uMin, hμMin, q uMax, lt_of_lt_of_le hμMin (huMax huMin_m), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let xv := WithLp.toLp 2 v
      have hxv_pos : 0 < ‖xv‖ := norm_pos_iff.mpr fun h0 ↦
        hv (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
      let u : EuclideanSpace ℝ (Fin d) := (‖xv‖)⁻¹ • xv
      have hu_m : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hxv_pos.ne']
      have hv_eq : v = ‖xv‖ • u.ofLp := by ext i; simp [u, xv, mul_inv_cancel_left₀ hxv_pos.ne']
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        have hn : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_m
        have hsq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [← hsq, hn, one_pow]
      have hvv : v ⬝ᵥ v = ‖xv‖ ^ 2 := by
        conv_lhs => rw [hv_eq]
        simp [dotProduct_smul, smul_dotProduct, hu_dot, sq]
      have hvPv : v ⬝ᵥ (P *ᵥ v) = ‖xv‖ ^ 2 * q u := by
        conv_lhs => rw [hv_eq]
        simp [q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]
      rw [hvv, hvPv]
      exact ⟨(mul_comm (q uMin) _).trans_le (mul_le_mul_of_nonneg_left (huMin hu_m) (sq_nonneg _)),
        (mul_le_mul_of_nonneg_left (huMax hu_m) (sq_nonneg _)).trans_eq (mul_comm _ _)⟩
  · have : IsEmpty (Fin d) := ⟨fun i ↦ absurd (lt_of_le_of_lt (Nat.zero_le _) i.isLt) hd⟩
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ ?_⟩
    rw [show v = 0 from funext isEmptyElim]; simp

/-- Frobenius norm squared `∑ i, ∑ j, (M i j) ^ 2` of a real matrix. -/
def frobNormSq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    frobNormSq M = ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2 := by rfl

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Transpose invariance of `frobNormSq`. -/
@[simp, grind =]
theorem frobNormSq_transpose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    frobNormSq Mᵀ = frobNormSq M := by
  rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]; rfl

/-- Cauchy–Schwarz bound `(M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobNormSq M * (v ⬝ᵥ v)`. -/
theorem dotProduct_mulVec_le_frobNormSq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobNormSq M * (v ⬝ᵥ v) := by
  rw [frobNormSq_def, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [← sq, Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) v

/-- Transfer an operator-norm squared bound from `Mᵀ` to `M`. -/
theorem transpose_mulVec_bound_to_mulVec_bound {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hMT : ∀ u : Fin a → ℝ, (Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ u) ≤ c * (u ⬝ᵥ u))
    (v : Fin b → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  let u : Fin a → ℝ := M *ᵥ v
  have hdot : u ⬝ᵥ u = (Mᵀ *ᵥ u) ⬝ᵥ v := by
    dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcs : (u ⬝ᵥ u) ^ 2 ≤ ((Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ u)) * (v ⬝ᵥ v) := by
    rw [hdot]; simpa only [← sq, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Mᵀ *ᵥ u) v
  have h2 : (u ⬝ᵥ u) ^ 2 ≤ (c * (u ⬝ᵥ u)) * (v ⬝ᵥ v) :=
    hcs.trans (mul_le_mul_of_nonneg_right (hMT u) (dotProduct_self_nonneg v))
  rcases (dotProduct_self_nonneg u).eq_or_lt with hu0 | hu_pos
  · rw [← hu0]; exact mul_nonneg hc (dotProduct_self_nonneg v)
  · exact le_of_mul_le_mul_left (by nlinarith) hu_pos

end HurwitzLyapunovAndRayleigh

section FlowLipschitzHelpers

/-- Squared Euclidean norm of `stackVec v`. -/
theorem eucNorm_stackVec_sq {N : ℕ} {n : Fin N → ℕ} (v : ∀ i : Fin N, Fin (n i) → ℝ) :
    eucNorm (stackVec v) ^ 2 = ∑ i : Fin N, v i ⬝ᵥ v i := by
  rw [eucNorm_sq, dotProduct, Fintype.sum_sigma]; simp only [stackVec_apply]; rfl

/-- Squared Euclidean norm of `stackProd v`. -/
theorem eucNorm_stackProd_sq {N q : ℕ} (v : Fin N → Fin q → ℝ) :
    eucNorm (stackProd v) ^ 2 = ∑ i : Fin N, v i ⬝ᵥ v i := by
  rw [eucNorm_sq, dotProduct, Fintype.sum_prod_type]; simp only [stackProd_apply]; rfl

/-- Squared Euclidean output consensus error equals `∑ i, (C_i (x_i - x̄_i)) ⬝ᵥ (C_i (x_i - x̄_i))`.
-/
theorem agentOutput_sub_replicateOut_sq {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) (x : ∀ i : Fin N, Fin (n i) → ℝ) :
    eucNorm (agentOutput sys x - replicateOut N (yStar f hCost).ofLp) ^ 2 =
      ∑ i : Fin N,
        (sys.C i *ᵥ (x i - eqXBar f hCost P i)) ⬝ᵥ (sys.C i *ᵥ (x i - eqXBar f hCost P i)) := by
  have heq : agentOutput sys x - replicateOut N (yStar f hCost).ofLp =
      stackProd fun i ↦ sys.C i *ᵥ (x i - eqXBar f hCost P i) := by
    ext ⟨i, k⟩
    simp only [Pi.sub_apply, agentOutput_apply, replicateOut_apply, stackProd_apply,
      Matrix.mulVec_sub, output_eqXBar]
  rw [heq, eucNorm_stackProd_sq]

/-- Sup-norm Lipschitz bound for matrix-vector multiplication. -/
theorem mulVec_sub_norm_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (u v : Fin b → ℝ) :
    ‖M *ᵥ u - M *ᵥ v‖ ≤ ‖M.mulVecLin.toContinuousLinearMap‖ * ‖u - v‖ := by
  rw [← Matrix.mulVec_sub]; exact M.mulVecLin.toContinuousLinearMap.le_opNorm (u - v)

private lemma norm_toLp_le_nat_mul {q : ℕ} (u : Fin q → ℝ) :
    ‖WithLp.toLp 2 u‖ ≤ (q : ℝ) * ‖u‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg q) (norm_nonneg u), ?_⟩
  have hsum : ∑ k : Fin q, ‖u k‖ ^ 2 ≤ (q : ℝ) * ‖u‖ ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm u k) 2).trans_eq (by simp)
  have hq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast (Nat.le_mul_self q).trans_eq (by ring)
  exact hsum.trans ((mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans_eq (by ring))

/-- Sup-norm Lipschitz bound for `u ↦ (gradient (f i) (WithLp.toLp 2 u)).ofLp`. -/
theorem grad_ofLp_lip {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (i : Fin N) (u₁ u₂ : Fin q → ℝ) :
    ‖(gradient (f i) (WithLp.toLp 2 u₁)).ofLp - (gradient (f i) (WithLp.toLp 2 u₂)).ofLp‖ ≤
      (M i * (q : ℝ)) * ‖u₁ - u₂‖ := by
  have h1 : ‖(gradient (f i) (WithLp.toLp 2 u₁)).ofLp -
      (gradient (f i) (WithLp.toLp 2 u₂)).ofLp‖ ≤
      ‖gradient (f i) (WithLp.toLp 2 u₁) - gradient (f i) (WithLp.toLp 2 u₂)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦
      PiLp.norm_apply_le (gradient (f i) (WithLp.toLp 2 u₁) - gradient (f i) (WithLp.toLp 2 u₂)) k
  have h3 : ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖ ≤ (q : ℝ) * ‖u₁ - u₂‖ := by
    simpa only [← WithLp.toLp_sub] using norm_toLp_le_nat_mul (u₁ - u₂)
  exact h1.trans ((localCost_grad_lipschitz hCost i _ _).trans
    ((mul_le_mul_of_nonneg_left h3 (hCost.M_pos i).le).trans_eq (by ring)))

/-- Sup-norm Lipschitz bound for the relative-output Laplacian coupling term. -/
theorem laplacian_diff_bound {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ) (γ₁ : ℝ)
    (x₁ x₂ : ∀ i : Fin N, Fin (n i) → ℝ) (i : Fin N) :
    ‖γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x₁ i - sys.C j *ᵥ x₁ j) -
        γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x₂ i - sys.C j *ᵥ x₂ j)‖ ≤
      (|γ₁| * ∑ j : Fin N, |A i j| * (‖(sys.C i).mulVecLin.toContinuousLinearMap‖ +
        ‖(sys.C j).mulVecLin.toContinuousLinearMap‖)) * ‖x₁ - x₂‖ := by
  have hCx : ∀ j, ‖sys.C j *ᵥ x₁ j - sys.C j *ᵥ x₂ j‖ ≤
      ‖(sys.C j).mulVecLin.toContinuousLinearMap‖ * ‖x₁ - x₂‖ := fun j ↦
    (mulVec_sub_norm_le (sys.C j) (x₁ j) (x₂ j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x₁ - x₂) j) (norm_nonneg _))
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  have hsum : ‖∑ j, (A i j • (sys.C i *ᵥ x₁ i - sys.C j *ᵥ x₁ j) -
      A i j • (sys.C i *ᵥ x₂ i - sys.C j *ᵥ x₂ j))‖ ≤
      (∑ j, |A i j| * (‖(sys.C i).mulVecLin.toContinuousLinearMap‖ +
        ‖(sys.C j).mulVecLin.toContinuousLinearMap‖)) * ‖x₁ - x₂‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← smul_sub, sub_sub_sub_comm, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (hCx i) (hCx j)).trans_eq (add_mul _ _ _).symm)) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm

end FlowLipschitzHelpers

end Papers.arxiv_2111_08471
