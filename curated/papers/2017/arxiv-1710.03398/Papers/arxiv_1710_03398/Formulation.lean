module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03398.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Problem Formulation, Orthogonal Reduction, and Consensus Equivalence

Formalization of the multi-agent problem formulation, digraph Laplacian properties, orthogonal
coordinate transformation, and consensus-to-stability reduction:

1. **Digraph Laplacian properties and global closed-loop dynamics**: zero row sum
   `digraphLaplacian_mulVec_one` and equivalence between the Kronecker global trajectory and
   node-level distributed state feedback `masClosedLoopTrajectory_eq_agentTrajectory`.
2. **Sufficient conditions for standing Laplacian bounds**: symmetry plus spectral upper bound
   $\mathcal{L}(k) \le 2 I$ (`assumptionL_of_isSymm_of_le_two`) or bounded diagonal entries
   $\mathcal{L}_{i,i}(k) \le 1$ (`assumptionL_of_isSymm_of_diag_le_one`), together with
   quadratic and operator-norm bounds `assumptionL_mulVec_norm_sq_le` and
   `assumptionL_opNorm_bound`.
3. **Orthogonal consensus frame and block-triangular reduction**: existence of an orthonormal
   consensus basis (`exists_orthogonalConsensusFrame`), vanishing cross-coupling
   `remark1_crossLaplacian_eq_zero`, inheritance of the Laplacian inequality
   `remark1_reducedLaplacian_ineq`, decoupled transformed dynamics `transformedSystem_eq`,
   equivalence of global state consensus to asymptotic stability of the reduced error system
   `lemma1_consensus_iff_reduced_asymp_stable`, and feedback-loop factorization
   `remark2_reducedClosedLoopMatrix_eq`.

## Main declarations

- `Papers.arxiv_1710_03398.digraphLaplacian_mulVec_one`,
  `Papers.arxiv_1710_03398.masClosedLoopTrajectory_eq_agentTrajectory`.
- `Papers.arxiv_1710_03398.assumptionL_of_isSymm_of_le_two`,
  `Papers.arxiv_1710_03398.assumptionL_of_isSymm_of_diag_le_one`,
  `Papers.arxiv_1710_03398.assumptionL_mulVec_norm_sq_le`,
  `Papers.arxiv_1710_03398.assumptionL_opNorm_bound`.
- `Papers.arxiv_1710_03398.exists_orthogonalConsensusFrame`,
  `Papers.arxiv_1710_03398.remark1_crossLaplacian_eq_zero`,
  `Papers.arxiv_1710_03398.remark1_reducedLaplacian_ineq`,
  `Papers.arxiv_1710_03398.transformedSystem_eq`,
  `Papers.arxiv_1710_03398.lemma1_consensus_iff_reduced_asymp_stable`,
  `Papers.arxiv_1710_03398.remark2_reducedClosedLoopMatrix_eq`.
-/

public section

open Filter Matrix
open scoped Topology Kronecker

namespace Papers.arxiv_1710_03398

/-! ### 1. Digraph Laplacians and global Kronecker closed-loop dynamics -/

section LaplacianAndDynamics

/-- The all-ones vector lies in the right kernel of every weighted digraph Laplacian with zero
self-loops: $\mathcal{L}(a) \mathbf{1}_V = 0$. -/
theorem digraphLaplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (ha : ∀ i, a i i = 0) :
    digraphLaplacian a *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [mulVec, dotProduct, digraphLaplacian_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ r : V, a i r else -a i j) =
      -∑ j ∈ Finset.univ.erase i, a i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ ((Finset.ne_of_mem_erase hj).symm h).elim)]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha i, zero_add, add_neg_cancel]

private lemma digraphLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (ha : ∀ i, a i i = 0) (w : V → ℝ) (i : V) :
    (digraphLaplacian a *ᵥ w) i = ∑ j : V, a i j * (w i - w j) := by
  simp only [mulVec, dotProduct, digraphLaplacian_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have h1 : ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ r : V, a i r else -a i j) * w j =
      -∑ j ∈ Finset.univ.erase i, a i j * w j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ ((Finset.ne_of_mem_erase hj).symm h).elim), neg_mul]
  rw [h1]
  have h2 : ∑ j : V, a i j * (w i - w j) =
      (∑ j : V, a i j) * w i - (a i i * w i + ∑ j ∈ Finset.univ.erase i, a i j * w j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ a i x * w x) (Finset.mem_univ i)]
  rw [h2, ha i]
  ring

/-- The stacked Kronecker closed-loop trajectory agrees nodewise with the distributed
consensus control law $u_i(k) = -\mu F \sum_{j=1}^N a_{i,j}(k) [x_i(k) - x_j(k)]$. -/
theorem masClosedLoopTrajectory_eq_agentTrajectory {V S U : Type*}
    [Fintype V] [DecidableEq V] [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (a : ℕ → V → V → ℝ) (ha : ∀ k i, a k i i = 0)
    (L : ℕ → Matrix V V ℝ) (hL : ∀ k, L k = digraphLaplacian (a k))
    (x₀ : V × S → ℝ) :
    (fun k i s ↦ masClosedLoopTrajectory A B F μ L x₀ k (i, s)) =
      agentTrajectory A B (fun i s ↦ x₀ (i, s))
        (consensusControl μ F a (fun k i s ↦ masClosedLoopTrajectory A B F μ L x₀ k (i, s))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i s
    have hstep := congr_fun ih i
    simp only [agentTrajectory_succ, ← hstep, Pi.add_apply]
    simp only [masClosedLoopTrajectory_succ, masClosedLoopMatrix_def, sub_mulVec, smul_mulVec]
    have hkr1 : (((1 : Matrix V V ℝ) ⊗ₖ A) *ᵥ masClosedLoopTrajectory A B F μ L x₀ k) (i, s) =
        (A *ᵥ fun s' ↦ masClosedLoopTrajectory A B F μ L x₀ k (i, s')) s := by
      simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp [Matrix.one_apply]
    have hkr2 : ((L k ⊗ₖ (B * F)) *ᵥ masClosedLoopTrajectory A B F μ L x₀ k) (i, s) =
        (L k *ᵥ fun j ↦
          ((B * F) *ᵥ fun s' ↦ masClosedLoopTrajectory A B F μ L x₀ k (j, s')) s) i := by
      simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum,
        mul_assoc]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkr1, hkr2, hL k,
      digraphLaplacian_mulVec_apply (a k) (ha k)]
    have hbf : ∀ j : V,
        ((B * F) *ᵥ fun s' ↦ masClosedLoopTrajectory A B F μ L x₀ k (j, s')) s =
          (B *ᵥ (F *ᵥ fun s' ↦ masClosedLoopTrajectory A B F μ L x₀ k (j, s'))) s := by
      intro j
      rw [mulVec_mulVec]
    simp_rw [hbf]
    rw [sub_eq_add_neg]
    congr 1
    simp only [consensusControl_def, mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_sum,
      Finset.sum_apply, mulVec_sub, Pi.sub_apply, ← neg_mul]

end LaplacianAndDynamics

/-! ### 2. Sufficient conditions and quadratic bounds under Assumption (L) -/

section AssumptionLProperties

private lemma isDigraphLaplacian_isSymm_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hSymm : M.IsSymm) (hLap : IsDigraphLaplacian M) : M.PosSemidef := by
  obtain ⟨a, ha_nonneg, ha_diag, rfl⟩ := hLap
  refine PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun x ↦ ?_
  rw [star_trivial]
  have h1 : x ⬝ᵥ (digraphLaplacian a *ᵥ x) = ∑ i : V, ∑ j : V, a i j * x i * (x i - x j) := by
    simp only [dotProduct, digraphLaplacian_mulVec_apply a ha_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : x ⬝ᵥ (digraphLaplacian a *ᵥ x) = ∑ i : V, ∑ j : V, a i j * x j * (x j - x i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have haij : a j i = a i j := by
      by_cases hij : i = j
      · subst hij; rfl
      · have hM := congr_fun (congr_fun hSymm i) j
        simp only [transpose_apply, digraphLaplacian_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (Ne.symm hij h).elim), neg_inj] at hM
        exact hM
    rw [haij]
  have hdouble : 2 * (x ⬝ᵥ (digraphLaplacian a *ᵥ x)) =
      ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 := by
    rw [two_mul]
    calc x ⬝ᵥ (digraphLaplacian a *ᵥ x) + x ⬝ᵥ (digraphLaplacian a *ᵥ x)
        = ∑ i : V, ∑ j : V, a i j * x i * (x i - x j) +
            ∑ i : V, ∑ j : V, a i j * x j * (x j - x i) := congrArg₂ (· + ·) h1 h2
      _ = ∑ i : V, ∑ j : V, (a i j * x i * (x i - x j) + a i j * x j * (x j - x i)) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnonneg : 0 ≤ 2 * (x ⬝ᵥ (digraphLaplacian a *ᵥ x)) := by
    rw [hdouble]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha_nonneg i j) (sq_nonneg _)
  linarith

/-- If each $\mathcal{L}(k)$ is a symmetric digraph Laplacian with $\mathcal{L}(k) \le 2 I$
and $0 < \mu < 1$, then Assumption (L) holds with $\overline{\mu} = 1$. -/
theorem assumptionL_of_isSymm_of_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ → Matrix V V ℝ) (μ : ℝ)
    (hSymm : ∀ k, (L k).IsSymm) (hLap : ∀ k, IsDigraphLaplacian (L k))
    (hLeTwo : ∀ k, (2 • (1 : Matrix V V ℝ) - L k).PosSemidef)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    AssumptionL L μ 1 := by
  refine ⟨hμ₀, hμ₁, hLap, fun k ↦ ?_⟩
  have hLk_psd : (L k).PosSemidef := isDigraphLaplacian_isSymm_posSemidef (hSymm k) (hLap k)
  set X := L k
  set Y := 2 • (1 : Matrix V V ℝ) - L k
  have hX_herm : Xᴴ = X := hSymm k
  have hY_herm : Yᴴ = Y := (hLeTwo k).isHermitian
  have hXYX : (X * Y * X).PosSemidef := by
    simpa only [hX_herm] using (hLeTwo k).conjTranspose_mul_mul_same X
  have hYXY : (Y * X * Y).PosSemidef := by
    simpa only [hY_herm] using hLk_psd.conjTranspose_mul_mul_same Y
  have hsum : (X * Y * X + Y * X * Y).PosSemidef := hXYX.add hYXY
  have halg : X * Y * X + Y * X * Y =
      (2 : ℝ) • (L k + (L k)ᵀ - (1 : ℝ) • ((L k)ᵀ * L k)) := by
    have hL_trans : (L k)ᵀ = L k := hSymm k
    dsimp only [X, Y]
    rw [hL_trans, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul, mul_smul_comm, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [halg] at hsum
  simpa using hsum.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- If each $\mathcal{L}(k)$ is a symmetric digraph Laplacian whose diagonal entries satisfy
$\mathcal{L}_{i,i}(k) \le 1$ and $0 < \mu < 1$, then Assumption (L) holds with
$\overline{\mu} = 1$. -/
theorem assumptionL_of_isSymm_of_diag_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ → Matrix V V ℝ) (μ : ℝ)
    (hSymm : ∀ k, (L k).IsSymm) (hLap : ∀ k, IsDigraphLaplacian (L k))
    (hDiag : ∀ k i, L k i i ≤ 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    AssumptionL L μ 1 := by
  refine assumptionL_of_isSymm_of_le_two L μ hSymm hLap (fun k ↦ ?_) hμ₀ hμ₁
  obtain ⟨a, ha_nonneg, ha_diag, hL_eq⟩ := hLap k
  have hSymm_k : (2 • (1 : Matrix V V ℝ) - L k).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_smul, transpose_one, hSymm k]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hSymm_k fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, one_mulVec,
    nsmul_eq_mul]
  have h1 : x ⬝ᵥ (L k *ᵥ x) = ∑ i : V, ∑ j : V, a i j * x i * (x i - x j) := by
    rw [hL_eq]
    simp only [dotProduct, digraphLaplacian_mulVec_apply a ha_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have haij_symm : ∀ i j : V, a j i = a i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hM := congr_fun (congr_fun (hSymm k) i) j
      rw [hL_eq] at hM
      simp only [transpose_apply, digraphLaplacian_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (Ne.symm hij h).elim), neg_inj] at hM
      exact hM
  have h2 : x ⬝ᵥ (L k *ᵥ x) = ∑ i : V, ∑ j : V, a i j * x j * (x j - x i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [haij_symm i j]
  have hdouble : 2 * (x ⬝ᵥ (L k *ᵥ x)) = ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 := by
    rw [two_mul]
    calc x ⬝ᵥ (L k *ᵥ x) + x ⬝ᵥ (L k *ᵥ x)
        = ∑ i : V, ∑ j : V, a i j * x i * (x i - x j) +
            ∑ i : V, ∑ j : V, a i j * x j * (x j - x i) := congrArg₂ (· + ·) h1 h2
      _ = ∑ i : V, ∑ j : V, (a i j * x i * (x i - x j) + a i j * x j * (x j - x i)) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_eq : ∑ i : V, ∑ j : V, a i j * (2 * x i ^ 2 + 2 * x j ^ 2) =
      4 * ∑ i : V, (∑ r : V, a i r) * x i ^ 2 := by
    have hpart1 : ∑ i : V, ∑ j : V, a i j * (2 * x i ^ 2) =
        2 * ∑ i : V, (∑ r : V, a i r) * x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      ring
    have hpart2 : ∑ i : V, ∑ j : V, a i j * (2 * x j ^ 2) =
        2 * ∑ i : V, (∑ r : V, a i r) * x i ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrow : ∑ i : V, a i j = ∑ r : V, a j r :=
        Finset.sum_congr rfl fun i _ ↦ haij_symm j i
      rw [← Finset.sum_mul, hrow]
      ring
    simp only [mul_add, Finset.sum_add_distrib, hpart1, hpart2]
    ring
  have hbound : ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 ≤ 4 * (x ⬝ᵥ x) := by
    calc ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2
        ≤ ∑ i : V, ∑ j : V, a i j * (2 * x i ^ 2 + 2 * x j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (ha_nonneg i j)
          nlinarith [sq_nonneg (x i + x j)]
      _ = 4 * ∑ i : V, (∑ r : V, a i r) * x i ^ 2 := hsum_eq
      _ ≤ 4 * ∑ i : V, 1 * x i ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
          have hdi : ∑ r : V, a i r ≤ 1 := by
            have := hDiag k i
            rw [hL_eq, digraphLaplacian_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at this
            exact this
          exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      _ = 4 * (x ⬝ᵥ x) := by
          simp only [one_mul, dotProduct, sq]
  norm_num at *
  linarith

/-- Quadratic inequality implied by Assumption (L):
$\overline{\mu} \|\mathcal{L}(k) w\|_2^2 \le 2 w^\top \mathcal{L}(k) w$. -/
theorem assumptionL_mulVec_norm_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar)
    (k : ℕ) (w : V → ℝ) :
    μBar * ((L k *ᵥ w) ⬝ᵥ (L k *ᵥ w)) ≤ 2 * (w ⬝ᵥ (L k *ᵥ w)) := by
  obtain ⟨_, _, _, hPSD⟩ := hL
  have h := (hPSD k).dotProduct_mulVec_nonneg w
  rw [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h
  have h1 : w ⬝ᵥ ((L k)ᵀ *ᵥ w) = w ⬝ᵥ (L k *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h2 : w ⬝ᵥ (((L k)ᵀ * L k) *ᵥ w) = (L k *ᵥ w) ⬝ᵥ (L k *ᵥ w) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1, h2] at h
  linarith

/-- Operator-norm bound implied by Assumption (L):
$\|\mathcal{L}(k) w\|_2^2 \le \frac{4}{\overline{\mu}^2} \|w\|_2^2$. -/
theorem assumptionL_opNorm_bound {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar)
    (k : ℕ) (w : V → ℝ) :
    (L k *ᵥ w) ⬝ᵥ (L k *ᵥ w) ≤ (4 / μBar ^ 2) * (w ⬝ᵥ w) := by
  have hμBar : 0 < μBar := lt_trans hL.1 hL.2.1
  set u := L k *ᵥ w
  have hquad : μBar * (u ⬝ᵥ u) ≤ 2 * (w ⬝ᵥ u) := assumptionL_mulVec_norm_sq_le hL k w
  have hu_nonneg : 0 ≤ u ⬝ᵥ u := dotProduct_self_star_nonneg u
  have hw_nonneg : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w
  by_cases hu0 : u ⬝ᵥ u = 0
  · rw [hu0]
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg μBar)) hw_nonneg
  · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
    have hcs : (w ⬝ᵥ u) ^ 2 ≤ (w ⬝ᵥ w) * (u ⬝ᵥ u) := by
      have hinner : @inner ℝ (EuclideanSpace ℝ V) _ (WithLp.toLp 2 w) (WithLp.toLp 2 u) =
          w ⬝ᵥ u := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have hnorm_w : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ V)‖ ^ 2 = w ⬝ᵥ w := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have hnorm_u : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ V)‖ ^ 2 = u ⬝ᵥ u := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      rw [← hinner, ← hnorm_w, ← hnorm_u, ← mul_pow]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    have hsq : (μBar * (u ⬝ᵥ u)) ^ 2 ≤ (2 * (w ⬝ᵥ u)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμBar.le hu_nonneg) hquad 2
    have hmul : μBar ^ 2 * (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ 4 * (w ⬝ᵥ w) * (u ⬝ᵥ u) := by
      nlinarith
    have hcancel : μBar ^ 2 * (u ⬝ᵥ u) ≤ 4 * (w ⬝ᵥ w) :=
      le_of_mul_le_mul_right hmul hu_pos
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hμBar)]
    exact hcancel

end AssumptionLProperties

/-! ### 3. Orthogonal consensus frame, decoupled reduction, and consensus equivalence -/

section OrthogonalReduction

/-- Existence of an orthonormal consensus frame $V = [v_1 \;\; \widehat{V}] \in O(N)$ for any
finite agent set of cardinality $N \ge 2$. -/
theorem exists_orthogonalConsensusFrame {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    Nonempty (OrthogonalConsensusFrame V
      { i : V // i ≠ Classical.choice (Fintype.card_pos_iff.mp (by omega)) }) := by
  let i₀ : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let N : ℝ := Fintype.card V
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (Real.sqrt N)⁻¹
  let v₁ : V → ℝ := fun _ ↦ c
  have hv₁_dot : v₁ ⬝ᵥ v₁ = 1 := by
    simp only [v₁, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (c * c) = 1
    dsimp only [c]
    rw [← mul_assoc, mul_assoc N, ← mul_inv, Real.mul_self_sqrt hN_pos.le,
      mul_inv_cancel₀ hN_pos.ne']
  let e₁ : EuclideanSpace ℝ V := WithLp.toLp 2 v₁
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : V, ‖e₁.ofLp i‖ ^ 2 = 1 := by
      simpa [e₁, dotProduct, sq] using hv₁_dot
    rw [hsum, Real.sqrt_one]
  let w₀ : V → EuclideanSpace ℝ V := fun _ ↦ e₁
  have hortho : Orthonormal ℝ (({i₀} : Set V).domRestrict w₀) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i₀ := a.2
    have hb : b.1 = i₀ := b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp [Set.domRestrict_apply, w₀, he₁_norm]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hdim
  have hbi₀ : b i₀ = e₁ := hb i₀ (Set.mem_singleton i₀)
  let vHat : Matrix V { i : V // i ≠ i₀ } ℝ := Matrix.of fun r j ↦ (b j.1).ofLp r
  refine ⟨{
    v₁ := v₁
    vHat := vHat
    v₁_eq := rfl
    dotProduct_v₁_self := hv₁_dot
    transpose_vHat_mulVec_v₁ := by
      ext j
      simp only [mulVec, dotProduct, transpose_apply, vHat, Matrix.of_apply, Pi.zero_apply]
      have hinner : inner ℝ (b j.1) (b i₀) = 0 := b.orthonormal.2 j.2
      rw [PiLp.inner_apply, hbi₀] at hinner
      simpa [e₁, mul_comm] using hinner
    transpose_vHat_mul_vHat := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner := orthonormal_iff_ite.mp b.orthonormal j₂.1 j₁.1
      rw [PiLp.inner_apply] at hinner
      simp only [RCLike.inner_apply, conj_trivial] at hinner
      by_cases h : j₁ = j₂
      · subst h
        simp only [transpose_apply, vHat, Matrix.of_apply, ↓reduceIte] at hinner ⊢
        exact hinner
      · have hne : j₂.1 ≠ j₁.1 := fun heq ↦ h (Subtype.ext heq.symm)
        simp only [transpose_apply, vHat, Matrix.of_apply, h, hne, ↓reduceIte] at hinner ⊢
        exact hinner
    outer_add_outer_eq_one := by
      ext r₁ r₂
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
      simp only [transpose_apply, replicateCol_apply, vHat, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hv₁_r : ∀ r : V, v₁ r = (b i₀).ofLp r := fun r ↦ by rw [hbi₀]
      simp_rw [hv₁_r]
      have hsum_sub : ∑ j : { i : V // i ≠ i₀ }, (b j.1).ofLp r₁ * (b j.1).ofLp r₂ =
          ∑ i ∈ Finset.univ.erase i₀, (b i).ofLp r₁ * (b i).ofLp r₂ := by
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_sub]
      have herase := Finset.add_sum_erase Finset.univ
        (fun i ↦ (b i).ofLp r₁ * (b i).ofLp r₂) (Finset.mem_univ i₀)
      rw [herase]
      have hparseval :=
        b.sum_inner_mul_inner (EuclideanSpace.single r₁ 1) (EuclideanSpace.single r₂ 1)
      have hinner_single : ∀ i : V, ∀ r : V,
          inner ℝ (EuclideanSpace.single r 1) (b i) = (b i).ofLp r := by
        intro i r
        rw [EuclideanSpace.inner_single_left]
        simp
      have hinner_single' : ∀ i : V, ∀ r : V,
          inner ℝ (b i) (EuclideanSpace.single r 1) = (b i).ofLp r := by
        intro i r
        rw [EuclideanSpace.inner_single_right]
        simp
      simp_rw [hinner_single, hinner_single'] at hparseval
      rw [hparseval, EuclideanSpace.inner_single_left]
      simp
  }⟩

/-- **Remark 1** (Section II, Eq. (5)): under Assumption (L), the consensus direction $v_1$
also lies in the left kernel of $\mathcal{L}(k)$, so the cross-coupling row vector
$\ell(k) = v_1^\top \mathcal{L}(k) \widehat{V}$ vanishes identically. -/
theorem remark1_crossLaplacian_eq_zero {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red)
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar) (k : ℕ) :
    (L k)ᵀ *ᵥ frame.v₁ = 0 ∧ crossLaplacian frame (L k) = 0 := by
  obtain ⟨_, _, hLap, hPSD⟩ := hL
  obtain ⟨a, _, ha_diag, hLk_eq⟩ := hLap k
  have hLk_v₁ : L k *ᵥ frame.v₁ = 0 := by
    have hv₁_smul : frame.v₁ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (fun _ ↦ (1 : ℝ)) := by
      ext i; simp [frame.v₁_eq]
    rw [hv₁_smul, mulVec_smul, hLk_eq, digraphLaplacian_mulVec_one a ha_diag, smul_zero]
  set M := L k + (L k)ᵀ - μBar • ((L k)ᵀ * L k)
  have hMv₁ : M *ᵥ frame.v₁ = (L k)ᵀ *ᵥ frame.v₁ := by
    dsimp only [M]
    rw [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hLk_v₁, mulVec_zero, smul_zero,
      zero_add, sub_zero]
  have hquad : star frame.v₁ ⬝ᵥ (M *ᵥ frame.v₁) = 0 := by
    rw [star_trivial, hMv₁, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hLk_v₁,
      dotProduct_zero]
  have hTv₁ : (L k)ᵀ *ᵥ frame.v₁ = 0 := by
    rw [← hMv₁]
    exact (hPSD k).dotProduct_mulVec_zero_iff.mp hquad
  refine ⟨hTv₁, ?_⟩
  rw [crossLaplacian_def]
  have hleft : (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ * L k = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have := congr_fun hTv₁ j
    simpa [mulVec, dotProduct, mul_comm] using this
  rw [hleft, Matrix.zero_mul]

/-- **Remark 1** (Section II): under Assumption (L), the dimension-reduced Laplacian
$\widehat{\mathcal{L}}(k) = \widehat{V}^\top \mathcal{L}(k) \widehat{V}$ inherits the inequality
$\widehat{\mathcal{L}}(k) + \widehat{\mathcal{L}}(k)^\top \ge
\overline{\mu} \widehat{\mathcal{L}}(k)^\top \widehat{\mathcal{L}}(k)$. -/
theorem remark1_reducedLaplacian_ineq {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red)
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar) (k : ℕ) :
    (reducedLaplacian frame (L k) + (reducedLaplacian frame (L k))ᵀ -
      μBar • ((reducedLaplacian frame (L k))ᵀ * reducedLaplacian frame (L k))).PosSemidef := by
  have hTv₁ : (L k)ᵀ *ᵥ frame.v₁ = 0 := (remark1_crossLaplacian_eq_zero frame hL k).1
  have hTL_rep : (L k)ᵀ * Matrix.replicateCol (Fin 1) frame.v₁ = 0 := by
    ext r j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have := congr_fun hTv₁ r
    simpa [mulVec, dotProduct] using this
  have houter : frame.vHat * frame.vHatᵀ =
      1 - Matrix.replicateCol (Fin 1) frame.v₁ * (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ :=
    eq_sub_of_add_eq' frame.outer_add_outer_eq_one
  have hquad_term : (reducedLaplacian frame (L k))ᵀ * reducedLaplacian frame (L k) =
      frame.vHatᵀ * ((L k)ᵀ * L k) * frame.vHat := by
    rw [reducedLaplacian_def, transpose_mul, transpose_mul, transpose_transpose]
    calc frame.vHatᵀ * ((L k)ᵀ * frame.vHat) * (frame.vHatᵀ * L k * frame.vHat)
        = frame.vHatᵀ * ((L k)ᵀ * (frame.vHat * frame.vHatᵀ)) * L k * frame.vHat := by
          simp only [Matrix.mul_assoc]
      _ = frame.vHatᵀ * ((L k)ᵀ *
            (1 - Matrix.replicateCol (Fin 1) frame.v₁ *
              (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ)) * L k * frame.vHat := by
          rw [houter]
      _ = frame.vHatᵀ * ((L k)ᵀ * L k) * frame.vHat := by
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (L k)ᵀ, hTL_rep, Matrix.zero_mul,
            sub_zero]
          simp only [Matrix.mul_assoc]
  have hlin_term : reducedLaplacian frame (L k) + (reducedLaplacian frame (L k))ᵀ =
      frame.vHatᵀ * (L k + (L k)ᵀ) * frame.vHat := by
    rw [reducedLaplacian_def, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_add,
      Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  have hsmul_term : μBar • (frame.vHatᵀ * ((L k)ᵀ * L k) * frame.vHat) =
      frame.vHatᵀ * (μBar • ((L k)ᵀ * L k)) * frame.vHat := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
      Finset.sum_congr rfl fun r₃ _ ↦ by ring
  rw [hlin_term, hquad_term, hsmul_term, ← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa using (hL.2.2.2 k).conjTranspose_mul_mul_same frame.vHat

/-- Decoupled transformed dynamics (Section II, Eqs. (8a)–(8b)): under
Assumption (L), the orthogonal transformation $V^\top \otimes I_n$ decouples the global
closed-loop trajectory into the consensus-average dynamics and the reduced error trajectory. -/
theorem transformedSystem_eq {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U]
    (frame : OrthogonalConsensusFrame V V_red)
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    {L : ℕ → Matrix V V ℝ} {μBar : ℝ} (hL : AssumptionL L μ μBar)
    (x₀ : V × S → ℝ) (k : ℕ) :
    meanTrajectory frame (masClosedLoopTrajectory A B F μ L x₀) (k + 1) =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A) *ᵥ
        meanTrajectory frame (masClosedLoopTrajectory A B F μ L x₀) k ∧
    (frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ masClosedLoopTrajectory A B F μ L x₀ k =
      reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t))
        ((frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ x₀) k := by
  refine ⟨?_, ?_⟩
  · have hTv₁ : (L k)ᵀ *ᵥ frame.v₁ = 0 := (remark1_crossLaplacian_eq_zero frame hL k).1
    have hP₁L : (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ * L k = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have := congr_fun hTv₁ j
      simpa [mulVec, dotProduct, mul_comm] using this
    rw [meanTrajectory_def, meanTrajectory_def, masClosedLoopTrajectory_succ,
      masClosedLoopMatrix_def, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hP₁L,
      zero_kronecker, smul_zero, sub_zero]
    have hcomm : (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ ⊗ₖ A =
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A) *
          ((Matrix.replicateCol (Fin 1) frame.v₁)ᵀ ⊗ₖ (1 : Matrix S S ℝ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hcomm, ← mulVec_mulVec]
  · induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨a, _, ha_diag, hLk_eq⟩ := hL.2.2.1 k
      have hLk_v₁ : L k *ᵥ frame.v₁ = 0 := by
        have hv₁_smul : frame.v₁ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (fun _ ↦ (1 : ℝ)) := by
          ext i; simp [frame.v₁_eq]
        rw [hv₁_smul, mulVec_smul, hLk_eq, digraphLaplacian_mulVec_one a ha_diag, smul_zero]
      have hL_rep : L k * Matrix.replicateCol (Fin 1) frame.v₁ = 0 := by
        ext r j
        rw [Matrix.mul_apply, Matrix.zero_apply]
        have := congr_fun hLk_v₁ r
        simpa [mulVec, dotProduct] using this
      have hvHat_L : frame.vHatᵀ * L k = reducedLaplacian frame (L k) * frame.vHatᵀ := by
        calc frame.vHatᵀ * L k
            = frame.vHatᵀ * L k *
                (Matrix.replicateCol (Fin 1) frame.v₁ *
                  (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ + frame.vHat * frame.vHatᵀ) := by
              rw [frame.outer_add_outer_eq_one, Matrix.mul_one]
          _ = frame.vHatᵀ * (L k * Matrix.replicateCol (Fin 1) frame.v₁) *
                (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ +
              (frame.vHatᵀ * L k * frame.vHat) * frame.vHatᵀ := by
              rw [Matrix.mul_add]
              simp only [Matrix.mul_assoc]
          _ = reducedLaplacian frame (L k) * frame.vHatᵀ := by
              rw [hL_rep, Matrix.mul_zero, Matrix.zero_mul, zero_add, reducedLaplacian_def]
      rw [masClosedLoopTrajectory_succ, reducedTrajectory_succ, ← ih, mulVec_mulVec,
        mulVec_mulVec, masClosedLoopMatrix_def, reducedClosedLoopMatrix_def, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hvHat_L, Matrix.one_mul, Matrix.mul_one]

private lemma tendsto_finset_sum {α ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma 1** (Section II): under Assumption (L), the multi-agent system achieves global state
consensus if and only if the dimension-reduced error system is asymptotically stable. -/
theorem lemma1_consensus_iff_reduced_asymp_stable {V V_red S U : Type*}
    [Fintype V] [DecidableEq V] [Fintype V_red] [DecidableEq V_red] [Fintype S] [Fintype U]
    (frame : OrthogonalConsensusFrame V V_red)
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    {L : ℕ → Matrix V V ℝ} {μBar : ℝ} (hL : AssumptionL L μ μBar) :
    AchievesGlobalStateConsensus A B F μ L ↔
      IsReducedAsympStable A B F μ (fun k ↦ reducedLaplacian frame (L k)) := by
  classical
  have hV_nonempty : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hdot := frame.dotProduct_v₁_self
    simp [dotProduct] at hdot
  rcases hV_nonempty with ⟨i₀⟩
  constructor
  · intro hcons xHat₀
    let x₀' : V × S → ℝ := (frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ xHat₀
    have hxHat₀ : (frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ x₀' = xHat₀ := by
      dsimp only [x₀']
      rw [mulVec_mulVec, ← mul_kronecker_mul, frame.transpose_vHat_mul_vHat, Matrix.mul_one,
        one_kronecker_one, one_mulVec]
    have htraj : ∀ k : ℕ, reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k =
        (frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ masClosedLoopTrajectory A B F μ L x₀' k := by
      intro k
      rw [← hxHat₀, (transformedSystem_eq frame A B F μ hL x₀' k).2]
    rw [tendsto_pi_nhds]
    intro ⟨r, s⟩
    have hsum_col : ∑ j : V, frame.vHat j r = 0 := by
      have hv₁ := congr_fun frame.transpose_vHat_mulVec_v₁ r
      simp only [mulVec, dotProduct, transpose_apply, frame.v₁_eq, ← Finset.sum_mul,
        Pi.zero_apply, mul_eq_zero] at hv₁
      have hcard_pos : 0 < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
      have hsqrt_ne : (Real.sqrt (Fintype.card V : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr hcard_pos)
      exact hv₁.resolve_right hsqrt_ne
    have hcoord : ∀ k : ℕ,
        reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k (r, s) =
          ∑ j : V, frame.vHat j r *
            (masClosedLoopTrajectory A B F μ L x₀' k (j, s) -
              masClosedLoopTrajectory A B F μ L x₀' k (i₀, s)) := by
      intro k
      rw [htraj k]
      simp only [mulVec, dotProduct, kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type]
      have hinner_s : ∀ j : V,
          ∑ s' : S, frame.vHat j r * (1 : Matrix S S ℝ) s s' *
            masClosedLoopTrajectory A B F μ L x₀' k (j, s') =
          frame.vHat j r * masClosedLoopTrajectory A B F μ L x₀' k (j, s) := by
        intro j
        simp [Matrix.one_apply]
      simp_rw [hinner_s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_col, zero_mul,
        sub_zero]
    simp_rw [hcoord]
    have hzero : (0 : ℝ) = ∑ j : V, frame.vHat j r * 0 := by simp
    rw [Pi.zero_apply, hzero]
    refine tendsto_finset_sum Finset.univ fun j _ ↦ ?_
    have hdiff := (tendsto_pi_nhds.mp (hcons x₀' j i₀) s)
    simpa using hdiff.const_mul (frame.vHat j r)
  · intro hstab x₀ i j
    let xHat₀ : V_red × S → ℝ := (frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ x₀
    have hred_tendsto := hstab xHat₀
    have hdecomp : ∀ k : ℕ, ∀ v : V, ∀ s : S,
        masClosedLoopTrajectory A B F μ L x₀ k (v, s) =
          (Real.sqrt (Fintype.card V : ℝ))⁻¹ *
            meanTrajectory frame (masClosedLoopTrajectory A B F μ L x₀) k (0, s) +
          ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
            reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (v, s) := by
      intro k v s
      set xk := masClosedLoopTrajectory A B F μ L x₀ k
      have hid : xk = ((Matrix.replicateCol (Fin 1) frame.v₁ *
          (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ + frame.vHat * frame.vHatᵀ) ⊗ₖ
          (1 : Matrix S S ℝ)) *ᵥ xk := by
        rw [frame.outer_add_outer_eq_one, one_kronecker_one, one_mulVec]
      have hsplit := congr_fun hid (v, s)
      rw [add_kronecker, add_mulVec, Pi.add_apply] at hsplit
      have h1 : (((Matrix.replicateCol (Fin 1) frame.v₁ *
          (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ) ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ xk) (v, s) =
          (Real.sqrt (Fintype.card V : ℝ))⁻¹ *
            meanTrajectory frame (masClosedLoopTrajectory A B F μ L x₀) k (0, s) := by
        have hfact : (Matrix.replicateCol (Fin 1) frame.v₁ *
            (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ) ⊗ₖ (1 : Matrix S S ℝ) =
            (Matrix.replicateCol (Fin 1) frame.v₁ ⊗ₖ (1 : Matrix S S ℝ)) *
              ((Matrix.replicateCol (Fin 1) frame.v₁)ᵀ ⊗ₖ (1 : Matrix S S ℝ)) := by
          rw [← mul_kronecker_mul, Matrix.mul_one]
        rw [hfact, ← mulVec_mulVec]
        change ((Matrix.replicateCol (Fin 1) frame.v₁ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
            meanTrajectory frame (masClosedLoopTrajectory A B F μ L x₀) k) (v, s) = _
        simp only [mulVec, dotProduct, kroneckerMap_apply, replicateCol_apply,
          Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          frame.v₁_eq]
        simp [Matrix.one_apply]
      have h2 : (((frame.vHat * frame.vHatᵀ) ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ xk) (v, s) =
          ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
            reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (v, s) := by
        have hfact : (frame.vHat * frame.vHatᵀ) ⊗ₖ (1 : Matrix S S ℝ) =
            (frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) * (frame.vHatᵀ ⊗ₖ (1 : Matrix S S ℝ)) := by
          rw [← mul_kronecker_mul, Matrix.mul_one]
        rw [hfact, ← mulVec_mulVec, (transformedSystem_eq frame A B F μ hL x₀ k).2]
      rw [hsplit, h1, h2]
    rw [tendsto_pi_nhds]
    intro s
    have hdiff : ∀ k : ℕ,
        masClosedLoopTrajectory A B F μ L x₀ k (i, s) -
          masClosedLoopTrajectory A B F μ L x₀ k (j, s) =
        ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
          reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (i, s) -
        ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
          reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (j, s) := by
      intro k
      rw [hdecomp k i s, hdecomp k j s]
      ring
    simp_rw [Pi.sub_apply, hdiff]
    have hlin_tendsto : ∀ v : V,
        Tendsto (fun k ↦ ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
          reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (v, s))
          atTop (𝓝 0) := by
      intro v
      have hformula : ∀ k : ℕ,
          ((frame.vHat ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ
            reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k) (v, s) =
          ∑ r : V_red, frame.vHat v r *
            reducedTrajectory A B F μ (fun t ↦ reducedLaplacian frame (L t)) xHat₀ k (r, s) := by
        intro k
        simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Matrix.one_apply]
      simp_rw [hformula]
      have hzero : (0 : ℝ) = ∑ r : V_red, frame.vHat v r * 0 := by simp
      rw [hzero]
      refine tendsto_finset_sum Finset.univ fun r _ ↦ ?_
      simpa using ((tendsto_pi_nhds.mp hred_tendsto (r, s)).const_mul (frame.vHat v r))
    simpa using (hlin_tendsto i).sub (hlin_tendsto j)

/-- **Remark 2** (Section II, Eq. (9)): feedback-loop representations of the reduced
closed-loop transition matrix $I_{N-1} \otimes A - \mu \widehat{\mathcal{L}}(k) \otimes (BF) =
\widehat{A} - \mu \widehat{B} \widehat{\mathcal{L}}_m(k) \widehat{F} =
(\widehat{A} - \widehat{B}\widehat{F}) + \widehat{B} \widehat{\Delta}_m(k) \widehat{F}$. -/
theorem remark2_reducedClosedLoopMatrix_eq {V_red S U : Type*}
    [Fintype V_red] [DecidableEq V_red] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat_k : Matrix V_red V_red ℝ) :
    reducedClosedLoopMatrix A B F μ LHat_k =
      reducedA A - μ • (reducedB B * reducedLaplacianM LHat_k * reducedF F) ∧
    reducedClosedLoopMatrix A B F μ LHat_k =
      (reducedA A - reducedB B * reducedF F) +
        reducedB B * (reducedDeltaM μ LHat_k * reducedF F) := by
  have h1 : reducedClosedLoopMatrix A B F μ LHat_k =
      reducedA A - μ • (reducedB B * reducedLaplacianM LHat_k * reducedF F) := by
    rw [reducedClosedLoopMatrix_def, reducedA_def, reducedB_def, reducedLaplacianM_def,
      reducedF_def, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← mul_kronecker_mul,
      Matrix.mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, reducedDeltaM_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

end OrthogonalReduction

end Papers.arxiv_1710_03398
