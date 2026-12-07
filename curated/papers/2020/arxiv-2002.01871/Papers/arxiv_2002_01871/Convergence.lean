module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliyu Muhammed Awwal, Poom Kumam, Hassan
   Mohammad, "Iterative algorithm with structured diagonal Hessian approximation for solving
   nonlinear least squares problems", arXiv:2002.01871v1, https://arxiv.org/abs/2002.01871v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_01871.Method
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence Analysis of the ASDH Algorithm

Formalization of Section 3 of Awwal, Kumam, and Mohammad (2020), *Iterative algorithm with
structured diagonal Hessian approximation for solving nonlinear least squares problems*
(`arXiv:2002.01871v1`), proved under standard Lean axioms:

- **Consequences of Assumptions A1 and A2 (Section 3, Eqs. (3.1)–(3.2), lines 461–464)**: uniform
  bounds on `‖F(x)‖`, `‖J(x)‖₂`, and `‖g(x)‖`, together with Lipschitz continuity of
  `g(x) = J(x)ᵀ F(x)` on the sublevel set `𝒟 = {x ∈ ℝⁿ | f(x) ≤ f(x₀)}`.
- **Lemma 3.1 (`\label{lem2}`, Eqs. (3.3)–(3.4))**: `asdhRun_inner_grad_d_le`, `asdhRun_norm_d_le`,
  and `asdhRun_direction_bounds` establishing `g_kᵀ d_k ≤ -m₁ ‖g_k‖²` and `‖d_k‖ ≤ m₂ ‖g_k‖` with
  `m₁ = 1 / u > 0` and `m₂ = 1 / l > 0`.
- **Lemma 3.2 (`\label{lem3}`)**: `asdhRun_obj_le_P_le_avgObj` proving `f(x_k) ≤ P_k ≤ ψ_k` for
  all `k ≥ 0`.
- **Lemma 3.3 (`\label{lem4}`)**: `asdhRun_P_antitone`, `asdhRun_obj_le_init`, and
  `asdhRun_mem_levelSet` proving `f(x_k) ≤ P_k ≤ f(x₀)` and `{x_k} ⊂ 𝒟`.
- **Theorem 3.4 (`asdh_global_convergence`, Eqs. (3.5)–(3.6))**: uniform positive step-size lower
  bound `exists_asdhRun_stepSize_lower_bound`, summability `asdhRun_summable_grad_sq_div_Q` of
  `∑ ‖g_k‖² / Q_{k+1}`, general global convergence `liminf_{k → ∞} ‖g_k‖ = 0`, and strong global
  convergence `lim_{k → ∞} ‖g_k‖ = 0` whenever `η_max < 1`.
-/

namespace Papers.arxiv_2002_01871

open Filter Set
open scoped InnerProductSpace Matrix Topology

public section

noncomputable section

/-! ### Consequences of Assumptions A1 and A2 -/

section AssumptionsConsequences

private lemma matrixTwoNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixTwoNorm (A + B) ≤ matrixTwoNorm A + matrixTwoNorm B := by
  rw [matrixTwoNorm_def, matrixTwoNorm_def, matrixTwoNorm_def]
  have hadd : (Matrix.toEuclideanLin (A + B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap +
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v i
    simp [Matrix.toEuclideanLin]
  rw [hadd]
  exact norm_add_le _ _

private lemma matrixTwoNorm_le_add_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixTwoNorm A ≤ matrixTwoNorm (A - B) + matrixTwoNorm B := by
  have heq : A = (A - B) + B := by abel
  conv_lhs => rw [heq]
  exact matrixTwoNorm_add_le (A - B) B

private lemma norm_transpose_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (Aᵀ.mulVec fun i ↦ v i) : EuclideanSpace ℝ (Fin n))‖ ≤
      matrixTwoNorm A * ‖v‖ := by
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Aᵀ.mulVec fun i ↦ v i)
  have hinner : inner ℝ w w = inner ℝ v (Matrix.toEuclideanLin A w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : Fin n, star (w j) * w j =
      ∑ i : Fin m, star ((A.mulVec fun j ↦ w j) i) * v i
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hleft : ∀ j : Fin n, w j * w j = ∑ i : Fin m, A i j * v i * w j := fun j ↦ by
      have hwj : w j = ∑ i : Fin m, A i j * v i := by
        simp [w, Matrix.mulVec, dotProduct]
      calc w j * w j = (∑ i : Fin m, A i j * v i) * w j := by rw [← hwj]
        _ = ∑ i : Fin m, A i j * v i * w j := Finset.sum_mul _ _ _
    simp_rw [hleft]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : ‖w‖ * ‖w‖ ≤ (matrixTwoNorm A * ‖v‖) * ‖w‖ := by
    calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := by ring
      _ = inner ℝ w w := (real_inner_self_eq_norm_sq w).symm
      _ = inner ℝ v (Matrix.toEuclideanLin A w) := hinner
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin A w‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (matrixTwoNorm A * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A w) (norm_nonneg v)
      _ = (matrixTwoNorm A * ‖v‖) * ‖w‖ := by ring
  rcases (norm_nonneg w).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (matrixTwoNorm_nonneg A) (norm_nonneg v)
  · exact le_of_mul_le_mul_right hsq hpos

/-- Under Assumptions A1 and A2, `‖F(x)‖` is uniformly bounded on `𝒟 = levelSet prob x₀`. -/
theorem exists_residual_bound_of_assumptions {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    ∃ ω₁ > 0, ∀ x ∈ levelSet prob x₀, ‖prob.F x‖ ≤ ω₁ := by
  have hL₂ := assump.L₂_pos
  have hω := assump.ω_pos
  refine ⟨2 * assump.L₂ * assump.ω + ‖prob.F x₀‖ + 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : x₀ ∈ levelSet prob x₀ := self_mem_levelSet prob x₀
  have hdiff : ‖x - x₀‖ ≤ 2 * assump.ω := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ assump.ω + assump.ω :=
          add_le_add (assump.levelSet_bdd x hx) (assump.levelSet_bdd x₀ hx0)
      _ = 2 * assump.ω := by ring
  have htri : ‖prob.F x‖ ≤ ‖prob.F x - prob.F x₀‖ + ‖prob.F x₀‖ := by
    have heq : prob.F x = (prob.F x - prob.F x₀) + prob.F x₀ := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hlip := assump.residual_lipschitz x hx x₀ hx0
  have hmul : assump.L₂ * ‖x - x₀‖ ≤ assump.L₂ * (2 * assump.ω) :=
    mul_le_mul_of_nonneg_left hdiff hL₂.le
  linarith

/-- Under Assumptions A1 and A2, `‖J(x)‖₂` is uniformly bounded on `𝒟 = levelSet prob x₀`. -/
theorem exists_jacobian_bound_of_assumptions {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    ∃ ω₂ > 0, ∀ x ∈ levelSet prob x₀, matrixTwoNorm (nlsJacobian prob x) ≤ ω₂ := by
  have hL₁ := assump.L₁_pos
  have hω := assump.ω_pos
  have hJ0 := matrixTwoNorm_nonneg (nlsJacobian prob x₀)
  refine ⟨2 * assump.L₁ * assump.ω + matrixTwoNorm (nlsJacobian prob x₀) + 1,
    by positivity, fun x hx ↦ ?_⟩
  have hx0 : x₀ ∈ levelSet prob x₀ := self_mem_levelSet prob x₀
  have hdiff : ‖x - x₀‖ ≤ 2 * assump.ω := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ assump.ω + assump.ω :=
          add_le_add (assump.levelSet_bdd x hx) (assump.levelSet_bdd x₀ hx0)
      _ = 2 * assump.ω := by ring
  have htri := matrixTwoNorm_le_add_sub (nlsJacobian prob x) (nlsJacobian prob x₀)
  have hlip := assump.jacobian_lipschitz x hx x₀ hx0
  have hmul : assump.L₁ * ‖x - x₀‖ ≤ assump.L₁ * (2 * assump.ω) :=
    mul_le_mul_of_nonneg_left hdiff hL₁.le
  linarith

/-- Under Assumptions A1 and A2, `‖g(x)‖` is uniformly bounded on `𝒟 = levelSet prob x₀`. -/
theorem exists_grad_bound_of_assumptions {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    ∃ ω₃ > 0, ∀ x ∈ levelSet prob x₀, ‖nlsGrad prob x‖ ≤ ω₃ := by
  obtain ⟨ω₁, hω₁, hF⟩ := exists_residual_bound_of_assumptions prob x₀ assump
  obtain ⟨ω₂, hω₂, hJ⟩ := exists_jacobian_bound_of_assumptions prob x₀ assump
  refine ⟨ω₂ * ω₁ + 1, by positivity, fun x hx ↦ ?_⟩
  have hg : ‖nlsGrad prob x‖ ≤ matrixTwoNorm (nlsJacobian prob x) * ‖prob.F x‖ :=
    norm_transpose_mulVec_le (nlsJacobian prob x) (prob.F x)
  calc ‖nlsGrad prob x‖
      ≤ matrixTwoNorm (nlsJacobian prob x) * ‖prob.F x‖ := hg
    _ ≤ ω₂ * ω₁ :=
        mul_le_mul (hJ x hx) (hF x hx) (norm_nonneg _) hω₂.le
    _ ≤ ω₂ * ω₁ + 1 := by linarith

/-- Under Assumptions A1 and A2, `g(x) = J(x)ᵀ F(x)` is Lipschitz continuous on `𝒟`
(Section 3, line 462). -/
theorem exists_grad_lipschitz_of_assumptions {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    ∃ L_g > 0, ∀ x ∈ levelSet prob x₀, ∀ y ∈ levelSet prob x₀,
      ‖nlsGrad prob x - nlsGrad prob y‖ ≤ L_g * ‖x - y‖ := by
  obtain ⟨ω₁, hω₁, hF⟩ := exists_residual_bound_of_assumptions prob x₀ assump
  obtain ⟨ω₂, hω₂, hJ⟩ := exists_jacobian_bound_of_assumptions prob x₀ assump
  have hL₁ := assump.L₁_pos
  have hL₂ := assump.L₂_pos
  refine ⟨assump.L₁ * ω₁ + ω₂ * assump.L₂ + 1, by positivity, fun x hx y hy ↦ ?_⟩
  let t₁ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((nlsJacobian prob x - nlsJacobian prob y)ᵀ.mulVec fun i ↦ prob.F x i)
  let t₂ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((nlsJacobian prob y)ᵀ.mulVec fun i ↦ (prob.F x - prob.F y) i)
  have hsplit : nlsGrad prob x - nlsGrad prob y = t₁ + t₂ := by
    ext j
    simp only [t₁, t₂, PiLp.sub_apply, PiLp.add_apply, nlsGrad_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have ht₁ : ‖t₁‖ ≤ (assump.L₁ * ω₁) * ‖x - y‖ := by
    calc ‖t₁‖ ≤ matrixTwoNorm (nlsJacobian prob x - nlsJacobian prob y) * ‖prob.F x‖ :=
          norm_transpose_mulVec_le _ _
      _ ≤ (assump.L₁ * ‖x - y‖) * ω₁ :=
          mul_le_mul (assump.jacobian_lipschitz x hx y hy) (hF x hx) (norm_nonneg _)
            (mul_nonneg assump.L₁_pos.le (norm_nonneg _))
      _ = (assump.L₁ * ω₁) * ‖x - y‖ := by ring
  have ht₂ : ‖t₂‖ ≤ (ω₂ * assump.L₂) * ‖x - y‖ := by
    calc ‖t₂‖ ≤ matrixTwoNorm (nlsJacobian prob y) * ‖prob.F x - prob.F y‖ :=
          norm_transpose_mulVec_le _ _
      _ ≤ ω₂ * (assump.L₂ * ‖x - y‖) :=
          mul_le_mul (hJ y hy) (assump.residual_lipschitz x hx y hy) (norm_nonneg _) hω₂.le
      _ = (ω₂ * assump.L₂) * ‖x - y‖ := by ring
  calc ‖nlsGrad prob x - nlsGrad prob y‖
      = ‖t₁ + t₂‖ := by rw [hsplit]
    _ ≤ ‖t₁‖ + ‖t₂‖ := norm_add_le t₁ t₂
    _ ≤ (assump.L₁ * ω₁) * ‖x - y‖ + (ω₂ * assump.L₂) * ‖x - y‖ := add_le_add ht₁ ht₂
    _ ≤ (assump.L₁ * ω₁ + ω₂ * assump.L₂ + 1) * ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y)]

end AssumptionsConsequences

/-! ### Lemma 3.1 (`\label{lem2}`): Sufficient Descent and Direction Norm Bound -/

section Lemma31

/-- Sufficient descent `⟪g_k, d_k⟫ ≤ -(1 / u) ‖g_k‖²` along `asdhRun` (Lemma 3.1, Eq. (3.3)). -/
theorem asdhRun_inner_grad_d_le {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤
      -(1 / p.u) * ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 := by
  set g := nlsGrad prob (asdhRun prob p x₀ k).x
  set h := (asdhRun prob p x₀ k).h
  have hu_pos : 0 < p.u := lt_of_lt_of_le zero_lt_one p.one_le_u
  rw [asdhRun_d_eq, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
  simp only [star_trivial, dotProduct, asdhDirection_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin n, (1 / p.u) * (g i) ^ 2 ≤ (g i) ^ 2 / h i := fun i ↦ by
    have hhi_pos : 0 < h i := asdhRun_h_pos prob p x₀ k i
    have hhi_le : h i ≤ p.u := (asdhRun_h_mem_Icc prob p x₀ k i).2
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hhi_pos hhi_le
  have hsum : (1 / p.u) * ∑ i : Fin n, (g i) ^ 2 ≤ ∑ i : Fin n, (g i) ^ 2 / h i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have heq : ∑ i : Fin n, -g i / h i * g i = -∑ i : Fin n, (g i) ^ 2 / h i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Norm bound `‖d_k‖ ≤ (1 / l) ‖g_k‖` along `asdhRun` (Lemma 3.1, Eq. (3.4)). -/
theorem asdhRun_norm_d_le {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(asdhRun prob p x₀ k).d‖ ≤ (1 / p.l) * ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ := by
  set g := nlsGrad prob (asdhRun prob p x₀ k).x
  set h := (asdhRun prob p x₀ k).h
  have hsq : ‖(asdhRun prob p x₀ k).d‖ ^ 2 ≤ ((1 / p.l) * ‖g‖) ^ 2 := by
    rw [asdhRun_d_eq, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [asdhDirection_apply, Real.norm_eq_abs, sq_abs]
    have hhi_pos : 0 < h i := asdhRun_h_pos prob p x₀ k i
    have hl_le : p.l ≤ h i := (asdhRun_h_mem_Icc prob p x₀ k i).1
    have hdiv : (g i) ^ 2 / (h i) ^ 2 ≤ (g i) ^ 2 / p.l ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos p.l_pos)
        (sq_le_sq.mpr (by rw [abs_of_pos p.l_pos, abs_of_pos hhi_pos]; exact hl_le))
    have heq1 : (-g i / h i) ^ 2 = (g i) ^ 2 / (h i) ^ 2 := by ring
    have heq2 : (1 / p.l) ^ 2 * (g i) ^ 2 = (g i) ^ 2 / p.l ^ 2 := by ring
    linarith
  have hrhs_nonneg : 0 ≤ (1 / p.l) * ‖g‖ :=
    mul_nonneg (one_div_nonneg.mpr p.l_pos.le) (norm_nonneg g)
  nlinarith [norm_nonneg (asdhRun prob p x₀ k).d]

/-- **Lemma 3.1 (`\label{lem2}`, Eqs. (3.3)–(3.4))**: there exist `m₁ > 0` and `m₂ > 0` such that
for all `k ≥ 0`, `⟪g_k, d_k⟫ ≤ -m₁ ‖g_k‖²` and `‖d_k‖ ≤ m₂ ‖g_k‖`. -/
theorem asdhRun_direction_bounds {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ m₁ > 0, ∃ m₂ > 0, ∀ k : ℕ,
      inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤
        -m₁ * ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 ∧
      ‖(asdhRun prob p x₀ k).d‖ ≤ m₂ * ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ := by
  have hu_pos : 0 < p.u := lt_of_lt_of_le zero_lt_one p.one_le_u
  exact ⟨1 / p.u, one_div_pos.mpr hu_pos, 1 / p.l, one_div_pos.mpr p.l_pos, fun k ↦
    ⟨asdhRun_inner_grad_d_le prob p x₀ k, asdhRun_norm_d_le prob p x₀ k⟩⟩

end Lemma31

/-! ### Lemma 3.2 (`\label{lem3}`) and Lemma 3.3 (`\label{lem4}`) -/

section Lemma32And33

private lemma asdhRun_alpha_nonneg {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ (asdhRun prob p x₀ k).α := by
  cases k with
  | zero => exact (asdhStepSize_pos _ _ _ _ _ _).le
  | succ k => exact (asdhStepSize_pos _ _ _ _ _ _).le

/-- Upper bound `Q_k ≤ k + 1` along `asdhRun` for all `k ≥ 0`. -/
theorem asdhRun_Q_le_succ {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (asdhRun prob p x₀ k).Q ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [asdhRun_zero]
  | succ k ih =>
    rw [asdhRun_succ]
    change p.η k * (asdhRun prob p x₀ k).Q + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1
    have hη_le : p.η k ≤ 1 := (p.η_mem k).2.trans p.ηMax_le_one
    have hQ_nonneg : 0 ≤ (asdhRun prob p x₀ k).Q := (asdhRun_Q_pos prob p x₀ k).le
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

/-- Nonmonotone reference bound `P_k ≤ ψ_k` along `asdhRun` for all `k ≥ 0`
(Lemma 3.2, Zhang–Hager Lemma 1.1). -/
theorem asdhRun_P_le_avgObj {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (asdhRun prob p x₀ k).P ≤ avgObj prob (fun i ↦ (asdhRun prob p x₀ i).x) k := by
  induction k with
  | zero => simp [asdhRun_zero, avgObj_def]
  | succ k ih =>
    let Pk := (asdhRun prob p x₀ k).P
    let Qk := (asdhRun prob p x₀ k).Q
    let fk1 := nlsObj prob (asdhRun prob p x₀ (k + 1)).x
    let a := p.η k * Qk
    have hη_nonneg : 0 ≤ p.η k := p.ηMin_nonneg.trans (p.η_mem k).1
    have hη_le : p.η k ≤ 1 := (p.η_mem k).2.trans p.ηMax_le_one
    have hQk_nonneg : 0 ≤ Qk := (asdhRun_Q_pos prob p x₀ k).le
    have hQk_le : Qk ≤ (k : ℝ) + 1 := asdhRun_Q_le_succ prob p x₀ k
    have ha_nonneg : 0 ≤ a := mul_nonneg hη_nonneg hQk_nonneg
    have ha_le : a ≤ (k : ℝ) + 1 := by nlinarith
    have hdesc : inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤ 0 := by
      rw [asdhRun_d_eq]
      exact inner_grad_asdhDirection_nonpos (asdhRun_h_pos prob p x₀ k) _
    have harm := (asdhRun_obj_le_P_and_armijo prob p x₀ k).2.2.1
    have hα_nonneg : 0 ≤ (asdhRun prob p x₀ k).α := asdhRun_alpha_nonneg prob p x₀ k
    have hfk1_le_Pk : fk1 ≤ Pk := by
      have hterm : p.θ * (asdhRun prob p x₀ k).α *
          inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.θ_pos.le hα_nonneg) hdesc
      linarith
    have hsum_ge : ((k : ℝ) + 1) * Pk ≤
        ∑ i ∈ Finset.range (k + 1), nlsObj prob (asdhRun prob p x₀ i).x := by
      rw [avgObj_def, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at ih
      linarith
    have hstep_avg : (a * Pk + fk1) / (a + 1) ≤ (((k : ℝ) + 1) * Pk + fk1) / ((k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (((k : ℝ) + 1) * Pk + fk1) * (a + 1) - (a * Pk + fk1) * ((k : ℝ) + 2) =
          (((k : ℝ) + 1) - a) * (Pk - fk1) := by ring
      have hprod_nonneg : 0 ≤ (((k : ℝ) + 1) - a) * (Pk - fk1) :=
        mul_nonneg (sub_nonneg.mpr ha_le) (sub_nonneg.mpr hfk1_le_Pk)
      linarith
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [asdhRun_succ]
    change (a * Pk + fk1) / (a + 1) ≤ avgObj prob (fun i ↦ (asdhRun prob p x₀ i).x) (k + 1)
    rw [avgObj_def, Finset.sum_range_succ (n := k + 1), hcast, one_div, inv_mul_eq_div]
    refine hstep_avg.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 3.2 (`\label{lem3}`)**: along `asdhRun`, `f(x_k) ≤ P_k ≤ ψ_k` for all `k ≥ 0`. -/
theorem asdhRun_obj_le_P_le_avgObj {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nlsObj prob (asdhRun prob p x₀ k).x ≤ (asdhRun prob p x₀ k).P ∧
      (asdhRun prob p x₀ k).P ≤ avgObj prob (fun i ↦ (asdhRun prob p x₀ i).x) k :=
  ⟨(asdhRun_obj_le_P_and_armijo prob p x₀ k).1, asdhRun_P_le_avgObj prob p x₀ k⟩

/-- Monotone decrease `P_{k+1} ≤ P_k` of the Zhang–Hager reference sequence along `asdhRun`. -/
theorem asdhRun_P_antitone {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone fun k : ℕ ↦ (asdhRun prob p x₀ k).P :=
  antitone_nat_of_succ_le fun k ↦ (asdhRun_obj_le_P_and_armijo prob p x₀ k).2.2.2

/-- **Lemma 3.3 (`\label{lem4}`)**: the iterates generated by ASDH satisfy `f(x_k) ≤ f(x₀)` for
every `k ≥ 0`. -/
theorem asdhRun_obj_le_init {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nlsObj prob (asdhRun prob p x₀ k).x ≤ nlsObj prob x₀ :=
  (asdhRun_obj_le_P_and_armijo prob p x₀ k).1.trans
    (asdhRun_P_antitone prob p x₀ (Nat.zero_le k))

/-- Every iterate `(asdhRun prob p x₀ k).x` remains in the sublevel set `𝒟 = levelSet prob x₀`. -/
theorem asdhRun_mem_levelSet {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (asdhRun prob p x₀ k).x ∈ levelSet prob x₀ :=
  asdhRun_obj_le_init prob p x₀ k

end Lemma32And33

/-! ### Uniform Step-Size Lower Bound and Theorem 3.4 -/

section GlobalConvergence

private lemma contDiff_nlsObj {m n : ℕ} (prob : NLSProblem m n) :
    ContDiff ℝ 2 (nlsObj prob) := by
  have heq : nlsObj prob = fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (prob.F z i) ^ 2 :=
    funext fun z ↦ nlsObj_eq_sum_sq prob z
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp
    prob.contDiff_F).pow 2

private lemma exists_lipschitz_grad_on_closedBall {m n : ℕ} (prob : NLSProblem m n) (R : ℝ) :
    ∃ L > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖nlsGrad prob y - nlsGrad prob z‖ ≤ L * ‖y - z‖ := by
  have hf2 : ContDiff ℝ 2 (nlsObj prob) := contDiff_nlsObj prob
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ (nlsObj prob))) :=
    (hf2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun y hy z hz ↦ ?_⟩
  have hdiff2 : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      DifferentiableAt ℝ (fderiv ℝ (nlsObj prob)) w := fun w _ ↦
    ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) w
  have hlip_fd : ‖fderiv ℝ (nlsObj prob) y - fderiv ℝ (nlsObj prob) z‖ ≤ max M 1 * ‖y - z‖ := by
    refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).norm_image_sub_le_of_norm_fderiv_le
      hdiff2 (fun w hw ↦ ?_) hz hy
    exact (hM w hw).trans (le_max_left M 1)
  have hy_eq : fderiv ℝ (nlsObj prob) y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (nlsGrad prob y) :=
    fderiv_nlsObj prob y
  have hz_eq : fderiv ℝ (nlsObj prob) z =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (nlsGrad prob z) :=
    fderiv_nlsObj prob z
  rw [hy_eq, hz_eq, ← map_sub, LinearIsometryEquiv.norm_map] at hlip_fd
  exact hlip_fd

/-- Under Assumptions A1 and A2, the nonmonotone Armijo step sizes `(asdhRun prob p x₀ k).α` admit
a uniform positive lower bound `α_min > 0` across all iterations `k ≥ 0`. -/
theorem exists_asdhRun_stepSize_lower_bound {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    ∃ αMin > 0, ∀ k : ℕ, αMin ≤ (asdhRun prob p x₀ k).α := by
  obtain ⟨ω₃, hω₃, hgrad_bdd⟩ := exists_grad_bound_of_assumptions prob x₀ assump
  let R : ℝ := assump.ω + (1 / p.l) * ω₃
  obtain ⟨L, hL, hgrad_lip⟩ := exists_lipschitz_grad_on_closedBall prob R
  have hu_pos : 0 < p.u := lt_of_lt_of_le zero_lt_one p.one_le_u
  have hl_pos := p.l_pos
  let m₁ : ℝ := 1 / p.u
  let C : ℝ := L / (2 * p.l ^ 2)
  have hm₁ : 0 < m₁ := one_div_pos.mpr hu_pos
  have hC : 0 < C := by positivity
  let αStar : ℝ := min 1 ((1 - p.θ) * m₁ / C)
  have hαStar_pos : 0 < αStar :=
    lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr p.θ_lt_one) hm₁) hC)
  have hαStar_le_one : αStar ≤ 1 := min_le_left _ _
  refine ⟨(1 / 2 : ℝ) * αStar, mul_pos (by norm_num) hαStar_pos, fun k ↦ ?_⟩
  let xk := (asdhRun prob p x₀ k).x
  let dk := (asdhRun prob p x₀ k).d
  let gk := nlsGrad prob xk
  let Pk := (asdhRun prob p x₀ k).P
  have hα_eq : (asdhRun prob p x₀ k).α =
      (1 / 2 : ℝ) ^ asdhBacktrackExp prob p.θ Pk xk dk gk := by
    cases k <;> rfl
  rw [hα_eq]
  refine Optimization.mul_le_pow_backtrackArmijoExp (by norm_num) (by norm_num)
    hαStar_pos hαStar_le_one fun α hα ↦ ?_
  have hα_pos : 0 < α := hα.1
  have hα_le_one : α ≤ 1 := hα.2.trans hαStar_le_one
  have hseg : ∀ t ∈ Icc (0 : ℝ) α, xk + t • dk ∈ Metric.closedBall 0 R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxk_mem : xk ∈ levelSet prob x₀ := asdhRun_mem_levelSet prob p x₀ k
    have hxk_norm : ‖xk‖ ≤ assump.ω := assump.levelSet_bdd xk hxk_mem
    have hdk_norm : ‖dk‖ ≤ (1 / p.l) * ω₃ :=
      (asdhRun_norm_d_le prob p x₀ k).trans
        (mul_le_mul_of_nonneg_left (hgrad_bdd xk hxk_mem) (one_div_nonneg.mpr p.l_pos.le))
    have ht_le : |t| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans hα_le_one
    calc ‖xk + t • dk‖ ≤ ‖xk‖ + ‖t • dk‖ := norm_add_le xk (t • dk)
      _ = ‖xk‖ + |t| * ‖dk‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ assump.ω + 1 * ((1 / p.l) * ω₃) :=
          add_le_add hxk_norm (mul_le_mul ht_le hdk_norm (norm_nonneg dk) zero_le_one)
      _ = R := by ring
  have hdesc_lem := Optimization.descent_lemma_of_gradient_lipschitzOn_segment (f := nlsObj prob)
    hα_pos.le hseg (fun z _ ↦ differentiableAt_nlsObj prob z)
    (fun y hy z hz ↦ by
      rw [gradient_nlsObj, gradient_nlsObj]
      exact hgrad_lip y hy z hz)
  rw [gradient_nlsObj] at hdesc_lem
  have hfk_le_Pk : nlsObj prob xk ≤ Pk := (asdhRun_obj_le_P_and_armijo prob p x₀ k).1
  have hdk_sq : (L / 2) * α ^ 2 * ‖dk‖ ^ 2 ≤ C * ‖gk‖ ^ 2 * α ^ 2 := by
    have hnorm_dk : ‖dk‖ ≤ (1 / p.l) * ‖gk‖ := asdhRun_norm_d_le prob p x₀ k
    have hsq : ‖dk‖ ^ 2 ≤ (1 / p.l ^ 2) * ‖gk‖ ^ 2 := by
      nlinarith [norm_nonneg dk, norm_nonneg gk,
        show ((1 / p.l) * ‖gk‖) ^ 2 = (1 / p.l ^ 2) * ‖gk‖ ^ 2 by ring]
    have hcoeff : (L / 2) * (1 / p.l ^ 2) = C := by
      dsimp [C]
      ring
    calc (L / 2) * α ^ 2 * ‖dk‖ ^ 2
        = ((L / 2) * ‖dk‖ ^ 2) * α ^ 2 := by ring
      _ ≤ ((L / 2) * ((1 / p.l ^ 2) * ‖gk‖ ^ 2)) * α ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg α)
      _ = C * ‖gk‖ ^ 2 * α ^ 2 := by rw [← hcoeff]; ring
  have hquad : asdhMerit prob Pk xk dk α ≤
      asdhMerit prob Pk xk dk 0 + α * inner ℝ gk dk + (C * ‖gk‖ ^ 2) * α ^ 2 := by
    rw [asdhMerit_of_ne_zero _ _ _ _ hα_pos.ne', asdhMerit_zero]
    linarith
  refine Optimization.armijo_of_quad_bound hα_pos hquad ?_
  have hα_div : α ≤ (1 - p.θ) * m₁ / C := hα.2.trans (min_le_right _ _)
  have hstep1 : C * α ≤ (1 - p.θ) * m₁ := by
    rwa [mul_comm, ← le_div_iff₀ hC]
  have hdesc_ineq : m₁ * ‖gk‖ ^ 2 ≤ -inner ℝ gk dk := by
    linarith [asdhRun_inner_grad_d_le prob p x₀ k]
  calc (C * ‖gk‖ ^ 2) * α = (C * α) * ‖gk‖ ^ 2 := by ring
    _ ≤ ((1 - p.θ) * m₁) * ‖gk‖ ^ 2 := mul_le_mul_of_nonneg_right hstep1 (sq_nonneg _)
    _ = (1 - p.θ) * (m₁ * ‖gk‖ ^ 2) := by ring
    _ ≤ (1 - p.θ) * (-inner ℝ gk dk) :=
        mul_le_mul_of_nonneg_left hdesc_ineq (sub_nonneg.mpr p.θ_lt_one.le)

/-- Summability of `∑_{k=0}^∞ ‖g_k‖² / Q_{k+1}` under Assumptions A1 and A2
(Zhang–Hager Theorem 2.2). -/
theorem asdhRun_summable_grad_sq_div_Q {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    Summable fun k : ℕ ↦
      ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q := by
  obtain ⟨αMin, hαMin_pos, hαMin⟩ := exists_asdhRun_stepSize_lower_bound prob p x₀ assump
  have hu_pos : 0 < p.u := lt_of_lt_of_le zero_lt_one p.one_le_u
  have hθ_pos := p.θ_pos
  let m₁ : ℝ := 1 / p.u
  let c₀ : ℝ := p.θ * αMin * m₁
  have hm₁ : 0 < m₁ := one_div_pos.mpr hu_pos
  have hc₀ : 0 < c₀ := by positivity
  have hstep : ∀ k : ℕ,
      c₀ * (‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q) ≤
        (asdhRun prob p x₀ k).P - (asdhRun prob p x₀ (k + 1)).P := fun k ↦ by
    let Pk := (asdhRun prob p x₀ k).P
    let Qk := (asdhRun prob p x₀ k).Q
    let Qk1 := (asdhRun prob p x₀ (k + 1)).Q
    let gk := nlsGrad prob (asdhRun prob p x₀ k).x
    let dk := (asdhRun prob p x₀ k).d
    let αk := (asdhRun prob p x₀ k).α
    let fk1 := nlsObj prob (asdhRun prob p x₀ (k + 1)).x
    have hQk1_pos : 0 < Qk1 := asdhRun_Q_pos prob p x₀ (k + 1)
    have hQk1_eq : Qk1 = p.η k * Qk + 1 := rfl
    have harm := (asdhRun_obj_le_P_and_armijo prob p x₀ k).2.2.1
    have hdesc := asdhRun_inner_grad_d_le prob p x₀ k
    have hfk1_le : fk1 ≤ Pk - p.θ * αk * m₁ * ‖gk‖ ^ 2 := by
      have hαk_nonneg : 0 ≤ αk := asdhRun_alpha_nonneg prob p x₀ k
      have hmul : p.θ * αk * inner ℝ gk dk ≤ p.θ * αk * (-m₁ * ‖gk‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdesc (mul_nonneg p.θ_pos.le hαk_nonneg)
      linarith
    have hPk1_le : (asdhRun prob p x₀ (k + 1)).P ≤
        Pk - (p.θ * αk * m₁) * (‖gk‖ ^ 2 / Qk1) := by
      rw [asdhRun_succ]
      change (p.η k * Qk * Pk + fk1) / Qk1 ≤ Pk - (p.θ * αk * m₁) * (‖gk‖ ^ 2 / Qk1)
      rw [div_le_iff₀ hQk1_pos]
      have hrhs : (Pk - (p.θ * αk * m₁) * (‖gk‖ ^ 2 / Qk1)) * Qk1 =
          Qk1 * Pk - p.θ * αk * m₁ * ‖gk‖ ^ 2 := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hQk1_pos.ne']
        ring
      rw [hrhs, hQk1_eq]
      linarith
    have hc₀_le : c₀ * (‖gk‖ ^ 2 / Qk1) ≤ (p.θ * αk * m₁) * (‖gk‖ ^ 2 / Qk1) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) hQk1_pos.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hαMin k) p.θ_pos.le) hm₁.le
    linarith
  have hsum_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q ≤
        nlsObj prob x₀ / c₀ := fun N ↦ by
    have hmul_sum : c₀ * ∑ k ∈ Finset.range N,
        ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q ≤
        nlsObj prob x₀ := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range N,
              c₀ * (‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 /
                (asdhRun prob p x₀ (k + 1)).Q)
          ≤ ∑ k ∈ Finset.range N,
              ((asdhRun prob p x₀ k).P - (asdhRun prob p x₀ (k + 1)).P) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = (asdhRun prob p x₀ 0).P - (asdhRun prob p x₀ N).P :=
            Finset.sum_range_sub' (fun k ↦ (asdhRun prob p x₀ k).P) N
        _ ≤ nlsObj prob x₀ := by
            have hPN : 0 ≤ (asdhRun prob p x₀ N).P := (asdhRun_obj_le_P_and_armijo prob p x₀ N).2.1
            have hP0 : (asdhRun prob p x₀ 0).P = nlsObj prob x₀ := rfl
            linarith
    rwa [le_div_iff₀ hc₀, mul_comm]
  exact summable_of_sum_range_le
    (fun k ↦ div_nonneg (sq_nonneg _) (asdhRun_Q_pos prob p x₀ (k + 1)).le) hsum_le

/-- Convergence `‖g_k‖² / Q_{k+1} → 0` as `k → ∞` under Assumptions A1 and A2. -/
theorem asdhRun_tendsto_grad_sq_div_Q {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    Tendsto
      (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q)
      atTop (𝓝 0) :=
  (asdhRun_summable_grad_sq_div_Q prob p x₀ assump).tendsto_atTop_zero

/-- **Theorem 3.4, first part**: under Assumptions A1 and A2, `liminf_{k → ∞} ‖g_k‖ = 0`. -/
theorem asdhRun_liminf_norm_grad_eq_zero {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    Filter.liminf (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop = 0 := by
  obtain ⟨ω₃, _, hgrad_bdd⟩ := exists_grad_bound_of_assumptions prob x₀ assump
  have hsum := asdhRun_summable_grad_sq_div_Q prob p x₀ assump
  have hfreq : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ k : ℕ in atTop, ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ≤ ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    by_contra hno
    push Not at hno
    have hge_term : ∀ k : ℕ,
        (if N ≤ k then ε ^ 2 else 0) * ((k + 2 : ℕ) : ℝ)⁻¹ ≤
          ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q := fun k ↦ by
      split_ifs with hk
      · have hgt : ε < ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ := hno k hk
        have hQk1_pos : 0 < (asdhRun prob p x₀ (k + 1)).Q := asdhRun_Q_pos prob p x₀ (k + 1)
        have hQk1_le : (asdhRun prob p x₀ (k + 1)).Q ≤ ((k + 2 : ℕ) : ℝ) := by
          have h := asdhRun_Q_le_succ prob p x₀ (k + 1)
          have hcast : (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
          rwa [hcast] at h
        rw [div_eq_mul_inv]
        exact mul_le_mul
          (sq_le_sq.mpr (by rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg _)]; exact hgt.le))
          (inv_anti₀ hQk1_pos hQk1_le) (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      · rw [zero_mul]
        exact div_nonneg (sq_nonneg _) (asdhRun_Q_pos prob p x₀ (k + 1)).le
    have hsum_tail : Summable fun k : ℕ ↦
        (if N ≤ k then ε ^ 2 else 0) * ((k + 2 : ℕ) : ℝ)⁻¹ :=
      Summable.of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) hge_term hsum
    have hsum_tail_shift : Summable fun j : ℕ ↦ ε ^ 2 * ((j + N + 2 : ℕ) : ℝ)⁻¹ := by
      have hcomp := hsum_tail.comp_injective (fun a b (hab : a + N = b + N) ↦ by omega)
      refine hcomp.congr fun j ↦ ?_
      simp [add_assoc, add_left_comm]
    have hsum_inv : Summable fun j : ℕ ↦ ((j + (N + 2) : ℕ) : ℝ)⁻¹ := by
      have hmul := hsum_tail_shift.mul_left (ε ^ 2)⁻¹
      refine hmul.congr fun j ↦ ?_
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      simp [hε2, add_assoc]
    have hsum_nat : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ :=
      (summable_nat_add_iff (N + 2)).mp hsum_inv
    exact Real.not_summable_natCast_inv hsum_nat
  have hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) :=
    ⟨ω₃, eventually_atTop.mpr ⟨0, fun k _ ↦ hgrad_bdd _ (asdhRun_mem_levelSet prob p x₀ k)⟩⟩
  have hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩⟩
  have hle0 : Filter.liminf (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (hfreq ε hε) hu_bdd_below
  have hge0 : 0 ≤ Filter.liminf (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop :=
    Filter.le_liminf_of_le hu_bdd_above.isCoboundedUnder_ge
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩)
  exact le_antisymm hle0 hge0

/-- **Theorem 3.4, second part**: if `η_max < 1` in addition to Assumptions A1 and A2, then
`lim_{k → ∞} ‖g_k‖ = 0`. -/
theorem asdhRun_tendsto_norm_grad_eq_zero_of_etaMax_lt_one {m n : ℕ} (prob : NLSProblem m n)
    (p : ASDHParams) (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀)
    (hηMax : p.ηMax < 1) :
    Tendsto (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop (𝓝 0) := by
  have hdenom_pos : 0 < 1 - p.ηMax := sub_pos.mpr hηMax
  have hQ_le : ∀ k : ℕ, (asdhRun prob p x₀ k).Q ≤ 1 / (1 - p.ηMax) := fun k ↦ by
    induction k with
    | zero =>
      rw [asdhRun_zero, one_le_div hdenom_pos]
      linarith [p.ηMin_nonneg, p.ηMin_le_ηMax]
    | succ k ih =>
      rw [asdhRun_succ]
      change p.η k * (asdhRun prob p x₀ k).Q + 1 ≤ 1 / (1 - p.ηMax)
      have hη_le : p.η k ≤ p.ηMax := (p.η_mem k).2
      have hQ_nonneg : 0 ≤ (asdhRun prob p x₀ k).Q := (asdhRun_Q_pos prob p x₀ k).le
      have hprod : p.η k * (asdhRun prob p x₀ k).Q ≤ p.ηMax * (1 / (1 - p.ηMax)) :=
        mul_le_mul hη_le ih hQ_nonneg (p.ηMin_nonneg.trans p.ηMin_le_ηMax)
      have hid : p.ηMax * (1 / (1 - p.ηMax)) + 1 = 1 / (1 - p.ηMax) := by
        field_simp [hdenom_pos.ne']
        ring
      linarith
  have hlim_div := asdhRun_tendsto_grad_sq_div_Q prob p x₀ assump
  have hlim_scaled : Tendsto (fun k : ℕ ↦
      (‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q) *
        (1 / (1 - p.ηMax))) atTop (𝓝 0) := by
    simpa using hlim_div.mul tendsto_const_nhds
  have hlim_sq : Tendsto (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_scaled
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
    have hQk1_pos : 0 < (asdhRun prob p x₀ (k + 1)).Q := asdhRun_Q_pos prob p x₀ (k + 1)
    calc ‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2
        = (‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q) *
            (asdhRun prob p x₀ (k + 1)).Q :=
          (div_mul_cancel₀ _ hQk1_pos.ne').symm
      _ ≤ (‖nlsGrad prob (asdhRun prob p x₀ k).x‖ ^ 2 / (asdhRun prob p x₀ (k + 1)).Q) *
            (1 / (1 - p.ηMax)) :=
          mul_le_mul_of_nonneg_left (hQ_le (k + 1))
            (div_nonneg (sq_nonneg _) hQk1_pos.le)
  have hlim_sqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simp only [Real.sqrt_zero, Function.comp_def] at hlim_sqrt
  refine hlim_sqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Theorem 3.4 (Section 3, lines 538–561)**: under Assumptions A1 and A2, the sequence `{x_k}`
generated by the ASDH algorithm stays inside `𝒟 = {x ∈ ℝⁿ | f(x) ≤ f(x₀)}` and satisfies
`liminf_{k → ∞} ‖g_k‖ = 0`; moreover, if `η_max < 1`, then `lim_{k → ∞} ‖g_k‖ = 0`. -/
theorem asdh_global_convergence {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (assump : ASDHAssumptions prob x₀) :
    (∀ k : ℕ, (asdhRun prob p x₀ k).x ∈ levelSet prob x₀) ∧
      Filter.liminf (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop = 0 ∧
      (p.ηMax < 1 →
        Tendsto (fun k : ℕ ↦ ‖nlsGrad prob (asdhRun prob p x₀ k).x‖) atTop (𝓝 0)) :=
  ⟨asdhRun_mem_levelSet prob p x₀,
   asdhRun_liminf_norm_grad_eq_zero prob p x₀ assump,
   asdhRun_tendsto_norm_grad_eq_zero_of_etaMax_lt_one prob p x₀ assump⟩

end GlobalConvergence

end

end

end Papers.arxiv_2002_01871
