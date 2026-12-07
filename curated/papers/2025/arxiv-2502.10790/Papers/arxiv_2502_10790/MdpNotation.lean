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

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# MDP Setup, State-Action Transitions, $L^2(\rho)$, Advantage Norm, and Laplacian

Section 2.1 of Yann Ollivier, *Which Features are Best for Successor Features?*
(`arXiv:2502.10790v1`): finite-state Markov decision processes on canonical
`ProbabilityTheory.IsMDPTransitionKernel` and `ProbabilityTheory.IsStochasticMatrix`, state-action
transition matrices $P_\pi = P \pi$, $Q$-functions, value functions, advantage functions,
stationary state-action distribution $\rho$ of an ergodic reference policy $\pi_0$, $L^2(\rho)$
and advantage inner products/norms, adjoints, the Laplacian $\Delta = I - \gamma P_{\pi_0}$, and
invertibility of $\Delta$ on $L^2_0(\rho)$ at $\gamma = 1$.

## Main declarations

- `Papers.arxiv_2502_10790.transitionKernelMatrix`, `Papers.arxiv_2502_10790.policyMatrix`,
  `Papers.arxiv_2502_10790.stateActionTransition`: matrix representations of $P$, $\pi$, and
  $P_\pi = P \pi$.
- `Papers.arxiv_2502_10790.qValue`, `Papers.arxiv_2502_10790.valueFunction`,
  `Papers.arxiv_2502_10790.advantageFunction`: $Q^\pi_r$, $V^\pi_r$, $A^\pi_r$, Bellman
  equation $\Delta Q^\pi_r = r$, and series representation.
- `Papers.arxiv_2502_10790.laplacian`, `Papers.arxiv_2502_10790.isUnit_laplacian`,
  `Papers.arxiv_2502_10790.laplacianOneInv`, `Papers.arxiv_2502_10790.zeroMeanSubspace`,
  `Papers.arxiv_2502_10790.qValueOne`: Laplacian operator and its inverse on $L^2_0(\rho)$.
- `Papers.arxiv_2502_10790.stationaryDist`, `Papers.arxiv_2502_10790.stationaryStateMarginal`,
  `Papers.arxiv_2502_10790.diagRho`, `Papers.arxiv_2502_10790.l2RhoInner`,
  `Papers.arxiv_2502_10790.l2RhoNormSq`, `Papers.arxiv_2502_10790.l2RhoAdjoint`,
  `Papers.arxiv_2502_10790.advInner`, `Papers.arxiv_2502_10790.advNormSq`.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 2.1 (`L273-393`).

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section StateActionOperators

variable {S A : Type*}

/-- The transition kernel matrix `P : Matrix (S × A) S ℝ` with entries `P_{(sa), s'} = P s a s'`. -/
def transitionKernelMatrix (P : S → A → S → ℝ) : Matrix (S × A) S ℝ :=
  Matrix.of fun sa s' ↦ P sa.1 sa.2 s'

/-- Definitional formula for `transitionKernelMatrix`. -/
lemma transitionKernelMatrix_def (P : S → A → S → ℝ) :
    transitionKernelMatrix P = Matrix.of fun sa s' ↦ P sa.1 sa.2 s' := (rfl)

/-- Entrywise evaluation of `transitionKernelMatrix`. -/
@[simp, grind =]
lemma transitionKernelMatrix_apply (P : S → A → S → ℝ) (sa : S × A) (s' : S) :
    transitionKernelMatrix P sa s' = P sa.1 sa.2 s' := (rfl)

/-- Policy matrix `π_mat : Matrix S (S × A) ℝ` with entries `π(a | s) * 1_{s = s'}`. -/
def policyMatrix [DecidableEq S] (π : Matrix S A ℝ) : Matrix S (S × A) ℝ :=
  Matrix.of fun s sa' ↦ if s = sa'.1 then π s sa'.2 else 0

/-- Definitional formula for `policyMatrix`. -/
lemma policyMatrix_def [DecidableEq S] (π : Matrix S A ℝ) :
    policyMatrix π = Matrix.of fun s sa' ↦ if s = sa'.1 then π s sa'.2 else 0 := (rfl)

/-- Entrywise evaluation of `policyMatrix`. -/
@[simp, grind =]
lemma policyMatrix_apply [DecidableEq S] (π : Matrix S A ℝ) (s : S) (sa' : S × A) :
    policyMatrix π s sa' = if s = sa'.1 then π s sa'.2 else 0 := (rfl)

/-- State-action transition matrix `P_π((s, a), (s', a')) = P(s' | s, a) * π(a' | s')`. -/
def stateActionTransition (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2

/-- Definitional formula for `stateActionTransition`. -/
lemma stateActionTransition_def (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    stateActionTransition P π =
      Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := (rfl)

/-- Entrywise evaluation of `stateActionTransition`. -/
@[simp, grind =]
lemma stateActionTransition_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ) (sa sa' : S × A) :
    stateActionTransition P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := (rfl)

/-- Matrix factorization `P_π = P * π` of the state-action transition matrix. -/
theorem stateActionTransition_eq_mul [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    stateActionTransition P π = transitionKernelMatrix P * policyMatrix π := by
  ext sa sa'
  simp [Matrix.mul_apply]

/-- Matrix factorization `P^π = π * P` of the state transition matrix. -/
theorem mdpPolicyTransitionMatrix_eq_mul [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyTransitionMatrix P π = policyMatrix π * transitionKernelMatrix P := by
  ext s s'
  simp only [mdpPolicyTransitionMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    policyMatrix_apply, transitionKernelMatrix_apply]
  rw [Finset.sum_eq_single s]
  · simp [mul_comm]
  · intro u _ hus
    simp [Ne.symm hus]
  · simp

/-- `stateActionTransition P π` is row-stochastic whenever `P` is an MDP transition kernel and
`π` is row-stochastic. -/
theorem isStochasticMatrix_stateActionTransition [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (stateActionTransition P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun sa sa' ↦ mul_nonneg (hP.nonneg sa.1 sa.2 sa'.1) (hπ.nonneg sa'.1 sa'.2),
    fun sa ↦ ?_⟩
  simp only [stateActionTransition_apply, Fintype.sum_prod_type]
  calc ∑ s' : S, ∑ a' : A, P sa.1 sa.2 s' * π s' a'
      = ∑ s' : S, P sa.1 sa.2 s' * ∑ a' : A, π s' a' := by
          refine Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ s' : S, P sa.1 sa.2 s' := by simp [hπ.row_sum]
    _ = 1 := hP.sum_eq_one sa.1 sa.2

/-- Laplacian operator `Δ = I - γ • P_π` on state-action functions. -/
def laplacian [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  (1 : Matrix (S × A) (S × A) ℝ) - γ • stateActionTransition P π

/-- Definitional formula for `laplacian`. -/
lemma laplacian_def [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) :
    laplacian P γ π = (1 : Matrix (S × A) (S × A) ℝ) - γ • stateActionTransition P π := (rfl)

/-- Entrywise evaluation of `laplacian`. -/
@[simp, grind =]
lemma laplacian_apply [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (sa sa' : S × A) :
    laplacian P γ π sa sa' =
      (if sa = sa' then 1 else 0) - γ * (P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2) := by
  simp [laplacian, Matrix.one_apply]

end StateActionOperators

section LaplacianInvertibility

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- If `M` is row-stochastic and `|γ| < 1`, then `(1 - γ • M) *ᵥ v = 0` implies `v = 0`. -/
private lemma mulVec_one_sub_smul_eq_zero_imp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ : |γ| < 1)
    {v : ι → ℝ} (hv : (1 - γ • M) *ᵥ v = 0) : v = 0 := by
  by_cases hne : IsEmpty ι
  · ext i; exact hne.elim i
  have : Nonempty ι := not_isEmpty_iff.mp hne
  have hMv : ∀ i, v i = γ * (M *ᵥ v) i := fun i ↦ by
    have hi := congrFun hv i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  have hnorm_le : ‖v‖ ≤ |γ| * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg γ) (norm_nonneg v))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, hMv i, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    calc |(M *ᵥ v) i| = |∑ j, M i j * v j| := rfl
      _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, M i j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
      _ ≤ ∑ j, M i j * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v j) ▸ norm_le_pi_norm v j) (hM.nonneg i j)
      _ = ‖v‖ := by rw [← Finset.sum_mul, hM.row_sum i, one_mul]
  have hzero : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hzero

/-- For any row-stochastic matrix `M` and `|γ| < 1`, the matrix `1 - γ • M` is invertible. -/
theorem isUnit_one_sub_smul_of_isStochasticMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit (1 - γ • M) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  rw [← sub_eq_zero]
  refine mulVec_one_sub_smul_eq_zero_imp hM hγ ?_
  rw [Matrix.mulVec_sub, hEq, sub_self]

/-- For `|γ| < 1`, the Laplacian `Δ = I - γ P_π` is invertible. -/
theorem isUnit_laplacian {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit (laplacian P γ π) :=
  isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_stateActionTransition hP hπ) hγ

/-- Summability of the discounted Neumann series `∑' t, γ^t • (M^t *ᵥ w)` for row-stochastic `M`
and `|γ| < 1`. -/
theorem summable_pow_mulVec_of_isStochasticMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ : |γ| < 1)
    (w : ι → ℝ) (i : ι) :
    Summable fun t : ℕ ↦ γ ^ t * ((M ^ t) *ᵥ w) i := by
  have hMpow : ∀ t : ℕ, IsStochasticMatrix (M ^ t) := fun t ↦ by
    induction t with
    | zero =>
      rw [pow_zero, isStochasticMatrix_iff]
      exact ⟨fun a b ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num,
        fun a ↦ by simp [Matrix.one_apply]⟩
    | succ t ih =>
      rw [pow_succ]
      rw [isStochasticMatrix_iff]
      refine ⟨fun a b ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (ih.nonneg a k) (hM.nonneg k b), fun a ↦ ?_⟩
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k : ι, ∑ b : ι, (M ^ t) a k * M k b
          = ∑ k : ι, (M ^ t) a k * ∑ b : ι, M k b :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k : ι, (M ^ t) a k := by simp [hM.row_sum]
        _ = 1 := ih.row_sum a
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right ‖w‖)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg γ) t)
  calc |((M ^ t) *ᵥ w) i| = |∑ j, (M ^ t) i j * w j| := rfl
    _ ≤ ∑ j, |(M ^ t) i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (M ^ t) i j * |w j| := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg ((hMpow t).nonneg i j)]
    _ ≤ ∑ j, (M ^ t) i j * ‖w‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs (w j) ▸ norm_le_pi_norm w j)
          ((hMpow t).nonneg i j)
    _ = ‖w‖ := by rw [← Finset.sum_mul, (hMpow t).row_sum i, one_mul]

/-- Explicit Neumann series for `(1 - γ • M)⁻¹ *ᵥ w` when `M` is row-stochastic and `|γ| < 1`. -/
theorem inv_one_sub_smul_mulVec_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ : |γ| < 1)
    (w : ι → ℝ) (i : ι) :
    ((1 - γ • M)⁻¹ *ᵥ w) i = ∑' t : ℕ, γ ^ t * ((M ^ t) *ᵥ w) i := by
  let x : ι → ℝ := fun k ↦ ∑' t : ℕ, γ ^ t * ((M ^ t) *ᵥ w) k
  have hx : (1 - γ • M) *ᵥ x = w := by
    ext k
    have hsum : ∀ j : ι, Summable fun t : ℕ ↦ γ ^ t * ((M ^ t) *ᵥ w) j :=
      summable_pow_mulVec_of_isStochasticMatrix hM hγ w
    have hsplit : x k = w k + ∑' t : ℕ, γ ^ (t + 1) * ((M ^ (t + 1)) *ᵥ w) k := by
      simpa [x] using (hsum k).tsum_eq_zero_add
    have hMx : γ * (M *ᵥ x) k = ∑' t : ℕ, γ ^ (t + 1) * ((M ^ (t + 1)) *ᵥ w) k := by
      have hmul_sum : ∀ j : ι,
          γ * (M k j * x j) = ∑' t : ℕ, γ ^ (t + 1) * (M k j * ((M ^ t) *ᵥ w) j) := fun j ↦ by
        dsimp only [x]
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun t ↦ by rw [pow_succ]; ring
      have hsj : ∀ j ∈ (Finset.univ : Finset ι),
          Summable fun t : ℕ ↦ γ ^ (t + 1) * (M k j * ((M ^ t) *ᵥ w) j) := by
        intro j _
        have hcongr : (fun t : ℕ ↦ γ * (M k j * (γ ^ t * ((M ^ t) *ᵥ w) j))) =
            fun t : ℕ ↦ γ ^ (t + 1) * (M k j * ((M ^ t) *ᵥ w) j) :=
          funext fun t ↦ by rw [pow_succ]; ring
        rw [← hcongr]
        exact ((hsum j).mul_left (M k j)).mul_left γ
      calc γ * (M *ᵥ x) k
          = ∑ j : ι, γ * (M k j * x j) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ j : ι, ∑' t : ℕ, γ ^ (t + 1) * (M k j * ((M ^ t) *ᵥ w) j) :=
              Finset.sum_congr rfl fun j _ ↦ hmul_sum j
        _ = ∑' t : ℕ, ∑ j : ι, γ ^ (t + 1) * (M k j * ((M ^ t) *ᵥ w) j) :=
              (Summable.tsum_finsetSum hsj).symm
        _ = ∑' t : ℕ, γ ^ (t + 1) * ((M ^ (t + 1)) *ᵥ w) k := by
              refine tsum_congr fun t ↦ ?_
              rw [← Finset.mul_sum]
              congr 1
              change ∑ j : ι, M k j * ((M ^ t) *ᵥ w) j = ((M ^ (t + 1)) *ᵥ w) k
              rw [pow_succ', ← Matrix.mulVec_mulVec]
              rfl
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [hsplit, hMx]
  have hunit := isUnit_one_sub_smul_of_isStochasticMatrix hM hγ
  have hdet : IsUnit (1 - γ • M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hx_eq : x = (1 - γ • M)⁻¹ *ᵥ w := by
    calc x = ((1 - γ • M)⁻¹ * (1 - γ • M)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - γ • M)⁻¹ *ᵥ w := by rw [hx]
  exact congrFun hx_eq.symm i

end LaplacianInvertibility

section ValueAndQFunctions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State value function $V^\pi_r(s)$ of policy $\pi$ for reward $r$ and discount $\gamma$. -/
noncomputable def valueFunction (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (s : S) : ℝ :=
  mdpPolicyValue P r γ π s

/-- Definitional formula for `valueFunction`. -/
lemma valueFunction_def (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    valueFunction P r γ π = mdpPolicyValue P r γ π := (rfl)

/-- Pointwise evaluation of `valueFunction`. -/
@[simp, grind =]
lemma valueFunction_apply (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (s : S) :
    valueFunction P r γ π s = mdpPolicyValue P r γ π s := (rfl)

/-- State-action $Q$-function
$Q^\pi_r(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi_r(s')$. -/
noncomputable def qValue (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (sa : S × A) : ℝ :=
  r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * valueFunction P r γ π s'

/-- Definitional formula for `qValue`. -/
lemma qValue_def (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    qValue P r γ π = fun sa ↦
      r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * valueFunction P r γ π s' := (rfl)

/-- Pointwise evaluation of `qValue`. -/
@[simp, grind =]
lemma qValue_apply (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (sa : S × A) :
    qValue P r γ π sa =
      r sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * valueFunction P r γ π s' := (rfl)

/-- Advantage function $A^\pi_r(s, a) = Q^\pi_r(s, a) - V^\pi_r(s)$. -/
noncomputable def advantageFunction (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (sa : S × A) : ℝ :=
  qValue P r γ π sa - valueFunction P r γ π sa.1

/-- Definitional formula for `advantageFunction`. -/
lemma advantageFunction_def (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    advantageFunction P r γ π = fun sa ↦ qValue P r γ π sa - valueFunction P r γ π sa.1 := (rfl)

/-- Pointwise evaluation of `advantageFunction`. -/
@[simp, grind =]
lemma advantageFunction_apply (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (sa : S × A) :
    advantageFunction P r γ π sa = qValue P r γ π sa - valueFunction P r γ π sa.1 := (rfl)

/-- Value function equals the policy expectation of the $Q$-function:
$V^\pi_r(s) = \sum_a \pi(a \mid s) Q^\pi_r(s, a)$. -/
theorem valueFunction_eq_sum_policy_mul_qValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    valueFunction P r γ π s = ∑ a : A, π s a * qValue P r γ π (s, a) := by
  have hbell := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP r hγ₀ hγ₁ hπ) s
  simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply,
    mdpPolicyTransitionMatrix_apply] at hbell
  rw [valueFunction_apply, ← hbell]
  simp only [qValue_apply, valueFunction_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · calc γ * ∑ s' : S, (∑ a : A, P s a s' * π s a) * mdpPolicyValue P r γ π s'
        = ∑ s' : S, ∑ a : A, π s a * (γ * (P s a s' * mdpPolicyValue P r γ π s')) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : A, ∑ s' : S, π s a * (γ * (P s a s' * mdpPolicyValue P r γ π s')) :=
            Finset.sum_comm
      _ = ∑ a : A, π s a * (γ * ∑ s' : S, P s a s' * mdpPolicyValue P r γ π s') := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]

/-- Matrix form $V^\pi_r = \pi Q^\pi_r$. -/
theorem valueFunction_eq_policyMatrix_mulVec [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    valueFunction P r γ π = policyMatrix π *ᵥ qValue P r γ π := by
  ext s
  rw [valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ s]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, policyMatrix_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hus; simp [Ne.symm hus]
  · simp

/-- Bellman equation for the $Q$-function: $Q^\pi_r = r + \gamma P_\pi Q^\pi_r$. -/
theorem qValue_bellman_eq [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    laplacian P γ π *ᵥ qValue P r γ π = Function.uncurry r := by
  ext ⟨s, a⟩
  simp only [Matrix.mulVec, dotProduct, laplacian_apply, Fintype.sum_prod_type,
    Function.uncurry_apply_pair]
  have hdiag : ∑ s' : S, ∑ a' : A,
      ((if (s, a) = (s', a') then (1 : ℝ) else 0) - γ * (P s a s' * π s' a')) *
        qValue P r γ π (s', a') =
      qValue P r γ π (s, a) -
        γ * ∑ s' : S, P s a s' * ∑ a' : A, π s' a' * qValue P r γ π (s', a') := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Prod.mk.injEq]
    congr 1
    · rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [Ne.symm hs']
      · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      ring
  rw [hdiag]
  simp_rw [← valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ]
  rw [qValue_apply]
  ring

/-- Inverse Laplacian representation $Q^\pi_r = \Delta^{-1} r$. -/
theorem qValue_eq_inv_laplacian_mulVec [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    qValue P r γ π = (laplacian P γ π)⁻¹ *ᵥ Function.uncurry r := by
  have hunit := isUnit_laplacian hP hπ (by rwa [abs_of_nonneg hγ₀])
  have hdet : IsUnit (laplacian P γ π).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc qValue P r γ π
      = ((laplacian P γ π)⁻¹ * laplacian P γ π) *ᵥ qValue P r γ π := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (laplacian P γ π)⁻¹ *ᵥ (laplacian P γ π *ᵥ qValue P r γ π) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (laplacian P γ π)⁻¹ *ᵥ Function.uncurry r := by
          rw [qValue_bellman_eq hP r hγ₀ hγ₁ hπ]

/-- Infinite-series representation $Q^\pi_r(s, a) = \sum_{t \ge 0} \gamma^t (P_\pi^t r)(s, a)$. -/
theorem qValue_eq_tsum [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (sa : S × A) :
    qValue P r γ π sa =
      ∑' t : ℕ, γ ^ t * (((stateActionTransition P π) ^ t) *ᵥ Function.uncurry r) sa := by
  rw [qValue_eq_inv_laplacian_mulVec hP r hγ₀ hγ₁ hπ]
  exact inv_one_sub_smul_mulVec_eq_tsum (isStochasticMatrix_stateActionTransition hP hπ)
    (by rwa [abs_of_nonneg hγ₀]) (Function.uncurry r) sa

/-- Linearity of `qValue` in the reward vector. -/
theorem qValue_add {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    qValue P (r₁ + r₂) γ π = qValue P r₁ γ π + qValue P r₂ γ π := by
  classical
  rw [qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ,
    qValue_eq_inv_laplacian_mulVec hP r₁ hγ₀ hγ₁ hπ,
    qValue_eq_inv_laplacian_mulVec hP r₂ hγ₀ hγ₁ hπ]
  have hfun : Function.uncurry (r₁ + r₂) = Function.uncurry r₁ + Function.uncurry r₂ := by
    ext ⟨s, a⟩; rfl
  rw [hfun, Matrix.mulVec_add]

/-- Homogeneity of `qValue` in the reward vector. -/
theorem qValue_smul {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : ℝ) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    qValue P (c • r) γ π = c • qValue P r γ π := by
  classical
  rw [qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ,
    qValue_eq_inv_laplacian_mulVec hP r hγ₀ hγ₁ hπ]
  have hfun : Function.uncurry (c • r) = c • Function.uncurry r := by
    ext ⟨s, a⟩; rfl
  rw [hfun, Matrix.mulVec_smul]

/-- For a constant reward `1`, `Q^π_1 = (1 - γ)⁻¹ • 1`. -/
theorem qValue_const_one {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (sa : S × A) :
    qValue P (fun _ _ ↦ (1 : ℝ)) γ π sa = (1 - γ)⁻¹ := by
  classical
  have hPπ := isStochasticMatrix_stateActionTransition hP hπ
  have hlap : laplacian P γ π *ᵥ (fun _ : S × A ↦ (1 - γ)⁻¹) = (1 : S × A → ℝ) := by
    ext x
    simp only [laplacian, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have hmul : (stateActionTransition P π *ᵥ fun _ : S × A ↦ (1 - γ)⁻¹) x = (1 - γ)⁻¹ := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
      have hsum : ∑ i : S × A, stateActionTransition P π x i = 1 := hPπ.row_sum x
      rw [hsum, one_mul]
    rw [hmul]
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
    field_simp [h1γ]
  have hunit := isUnit_laplacian hP hπ (by rwa [abs_of_nonneg hγ₀])
  have hdet : IsUnit (laplacian P γ π).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have heq : qValue P (fun _ _ ↦ (1 : ℝ)) γ π = fun _ ↦ (1 - γ)⁻¹ := by
    rw [qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ]
    calc (laplacian P γ π)⁻¹ *ᵥ Function.uncurry (fun _ _ ↦ (1 : ℝ))
        = (laplacian P γ π)⁻¹ *ᵥ (laplacian P γ π *ᵥ fun _ ↦ (1 - γ)⁻¹) := by
            rw [show Function.uncurry (fun (_ : S) (_ : A) ↦ (1 : ℝ)) = 1 from rfl, hlap]
      _ = ((laplacian P γ π)⁻¹ * laplacian P γ π) *ᵥ fun _ ↦ (1 - γ)⁻¹ :=
            Matrix.mulVec_mulVec _ _ _
      _ = fun _ ↦ (1 - γ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact congrFun heq sa

/-- At `γ = 0`, `Q^π_r` equals the reward `r`. -/
@[simp]
theorem qValue_zero_discount (P : S → A → S → ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) :
    qValue P r 0 π = Function.uncurry r := by
  ext ⟨s, a⟩; simp [qValue_apply]

/-- Additivity of `advantageFunction` in the reward vector. -/
theorem advantageFunction_add {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    advantageFunction P (r₁ + r₂) γ π =
      advantageFunction P r₁ γ π + advantageFunction P r₂ γ π := by
  ext ⟨s, a⟩
  simp only [advantageFunction_apply, Pi.add_apply,
    valueFunction_eq_sum_policy_mul_qValue hP _ hγ₀ hγ₁ hπ,
    qValue_add hP r₁ r₂ hγ₀ hγ₁ hπ, mul_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of `advantageFunction` in the reward vector. -/
theorem advantageFunction_smul {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : ℝ) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    advantageFunction P (c • r) γ π = c • advantageFunction P r γ π := by
  ext ⟨s, a⟩
  simp only [advantageFunction_apply, Pi.smul_apply, smul_eq_mul,
    valueFunction_eq_sum_policy_mul_qValue hP _ hγ₀ hγ₁ hπ,
    qValue_smul hP c r hγ₀ hγ₁ hπ]
  calc c * qValue P r γ π (s, a) - ∑ x : A, π s x * (c * qValue P r γ π (s, x))
      = c * qValue P r γ π (s, a) - c * ∑ x : A, π s x * qValue P r γ π (s, x) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = c * (qValue P r γ π (s, a) - ∑ x : A, π s x * qValue P r γ π (s, x)) := by ring

/-- The advantage of a constant reward is identically zero. -/
theorem advantageFunction_const {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (sa : S × A) :
    advantageFunction P (fun _ _ ↦ c) γ π sa = 0 := by
  have hc : (fun (_ : S) (_ : A) ↦ c) = c • (fun _ _ ↦ (1 : ℝ)) := by ext s a; simp
  rw [hc, advantageFunction_smul hP c _ hγ₀ hγ₁ hπ]
  simp only [Pi.smul_apply, smul_eq_mul, advantageFunction_apply, qValue_const_one hP hγ₀ hγ₁ hπ]
  rw [valueFunction_eq_sum_policy_mul_qValue hP _ hγ₀ hγ₁ hπ]
  simp_rw [qValue_const_one hP hγ₀ hγ₁ hπ]
  rw [← Finset.sum_mul, hπ.row_sum sa.1, one_mul, sub_self, mul_zero]

/-- At each state `s`, the `π`-expected advantage `∑ a, π s a * A^π_r (s, a)` equals `0`. -/
theorem sum_policy_mul_advantageFunction {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    ∑ a : A, π s a * advantageFunction P r γ π (s, a) = 0 := by
  simp_rw [advantageFunction_apply, mul_sub, Finset.sum_sub_distrib,
    ← valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ s,
    ← Finset.sum_mul, hπ.row_sum s, one_mul, sub_self]

end ValueAndQFunctions

section StationaryDistribution

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Stationary state-action distribution `ρ` of an irreducible reference policy `π₀`. -/
noncomputable def stationaryDist [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) : S × A → ℝ :=
  (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).stationary

/-- Definitional formula for `stationaryDist`. -/
lemma stationaryDist_def [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    stationaryDist hP hπ₀ hIrr =
      (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).stationary := (rfl)

/-- `stationaryDist` is a probability distribution on `S × A`. -/
theorem isProbDist_stationaryDist [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    IsProbDist (stationaryDist hP hπ₀ hIrr) :=
  (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).isProbDist_stationary

/-- `stationaryDist` sums to `1`. -/
theorem sum_stationaryDist [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    ∑ sa : S × A, stationaryDist hP hπ₀ hIrr sa = 1 :=
  (isProbDist_stationaryDist hP hπ₀ hIrr).sum_eq_one

/-- `stationaryDist` is stationary under `stateActionTransition P π₀`. -/
theorem isStationaryMeasure_stationaryDist [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    IsStationaryMeasure (stateActionTransition P π₀) (stationaryDist hP hπ₀ hIrr) :=
  (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).isStationaryMeasure_stationary

/-- Strict positivity `0 < ρ(s, a)` everywhere on `S × A` from irreducibility of `P_{π₀}`. -/
theorem stationaryDist_pos [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (sa : S × A) :
    0 < stationaryDist hP hπ₀ hIrr sa := by
  let hU := hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)
  rw [stationaryDist_def, hU.stationary_pos_iff_mem_uniqueClosedClass sa,
    Matrix.IsIrreducible.uniqueClosedClass_eq_univ hIrr hU]
  trivial

end StationaryDistribution

section StateMarginal

variable {S A : Type*} [Fintype A]

/-- Marginal distribution `ρ_S(s) = ∑ a, ρ(s, a)` on states. -/
def stationaryStateMarginal (ρ : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, ρ (s, a)

/-- Definitional formula for `stationaryStateMarginal`. -/
lemma stationaryStateMarginal_def (ρ : S × A → ℝ) (s : S) :
    stationaryStateMarginal ρ s = ∑ a : A, ρ (s, a) := (rfl)

/-- Strict positivity of `stationaryStateMarginal ρ s` when `ρ` is strictly positive and `A` is
nonempty. -/
theorem stationaryStateMarginal_pos [Nonempty A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) (s : S) :
    0 < stationaryStateMarginal ρ s :=
  Finset.sum_pos (fun a _ ↦ hρ (s, a)) Finset.univ_nonempty

/-- `stationaryStateMarginal` sums to `1` when `ρ` sums to `1`. -/
theorem sum_stationaryStateMarginal [Fintype S] {ρ : S × A → ℝ}
    (hρ : ∑ sa : S × A, ρ sa = 1) :
    ∑ s : S, stationaryStateMarginal ρ s = 1 := by
  simpa only [stationaryStateMarginal_def, ← Fintype.sum_prod_type] using hρ

/-- `stationaryStateMarginal ρ` is a probability distribution when `ρ` is. -/
theorem isProbDist_stationaryStateMarginal [Fintype S] {ρ : S × A → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (stationaryStateMarginal ρ) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ Finset.sum_nonneg fun a _ ↦ hρ.nonneg (s, a),
    sum_stationaryStateMarginal hρ.sum_eq_one⟩

/-- Disintegration `ρ(s, a) = ρ_S(s) * π₀(a | s)` for any invariant distribution `ρ` of
`P_{π₀}`. -/
theorem stationaryDist_eq_marginal_mul_policy [Fintype S]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    (s' : S) (a' : A) :
    ρ (s', a') = stationaryStateMarginal ρ s' * π₀ s' a' := by
  have h1 : ∀ a'' : A, ρ (s', a'') = (∑ s : S, ∑ a : A, ρ (s, a) * P s a s') * π₀ s' a'' := by
    intro a''
    have h := congrFun hstat (s', a'')
    simp only [Matrix.vecMul, dotProduct, stateActionTransition_apply, Fintype.sum_prod_type] at h
    calc ρ (s', a'')
        = ∑ s : S, ∑ a : A, ρ (s, a) * (P s a s' * π₀ s' a'') := h.symm
      _ = (∑ s : S, ∑ a : A, ρ (s, a) * P s a s') * π₀ s' a'' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum : stationaryStateMarginal ρ s' = ∑ s : S, ∑ a : A, ρ (s, a) * P s a s' := by
    rw [stationaryStateMarginal_def]
    simp_rw [h1]
    rw [← Finset.mul_sum, hπ₀.row_sum s', mul_one]
  rw [hsum]
  exact h1 a'

/-- If `ρ` is strictly positive and invariant under `P_{π₀}`, then `π₀ s a > 0` everywhere. -/
theorem policy_pos_of_stationaryDist_pos [Fintype S]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    (hρ_nonneg : ∀ sa, 0 ≤ ρ sa) (hρ_pos : ∀ sa, 0 < ρ sa) (s : S) (a : A) :
    0 < π₀ s a := by
  have hdis := stationaryDist_eq_marginal_mul_policy hπ₀ hstat s a
  have hmarg_nonneg : 0 ≤ stationaryStateMarginal ρ s :=
    Finset.sum_nonneg fun a' _ ↦ hρ_nonneg (s, a')
  have hprod : 0 < stationaryStateMarginal ρ s * π₀ s a := hdis ▸ hρ_pos (s, a)
  exact (pos_iff_pos_of_mul_pos hprod).mp
    (lt_of_le_of_ne hmarg_nonneg fun h0 ↦ by simp [← h0] at hprod)

/-- Stationarity of the state marginal `ρ_S ᵥ* P^{π₀} = ρ_S`. -/
theorem stationaryStateMarginal_isStationaryMeasure [Fintype S]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P π₀) (stationaryStateMarginal ρ) := by
  ext s'
  simp only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_apply]
  calc ∑ s : S, stationaryStateMarginal ρ s * ∑ a : A, P s a s' * π₀ s a
      = ∑ s : S, ∑ a : A, (stationaryStateMarginal ρ s * π₀ s a) * P s a s' := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s : S, ∑ a : A, ρ (s, a) * P s a s' := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← stationaryDist_eq_marginal_mul_policy hπ₀ hstat s a]
    _ = ∑ a' : A, (∑ s : S, ∑ a : A, ρ (s, a) * P s a s') * π₀ s' a' := by
          rw [← Finset.mul_sum, hπ₀.row_sum s', mul_one]
    _ = ∑ a' : A, ρ (s', a') := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          have h := congrFun hstat (s', a')
          simp only [Matrix.vecMul, dotProduct, stateActionTransition_apply,
            Fintype.sum_prod_type] at h
          calc (∑ s : S, ∑ a : A, ρ (s, a) * P s a s') * π₀ s' a'
              = ∑ s : S, ∑ a : A, ρ (s, a) * (P s a s' * π₀ s' a') := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ ↦ by ring
            _ = ρ (s', a') := h

end StateMarginal

end Papers.arxiv_2502_10790

