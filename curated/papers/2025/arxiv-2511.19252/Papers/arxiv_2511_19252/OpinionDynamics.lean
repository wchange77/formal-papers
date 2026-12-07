module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, "Exponential
   Consensus through Z-Control in High-Order Multi-Agent Systems", arXiv:2511.19252 (v1),
   https://arxiv.org/abs/2511.19252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2511_19252.ConsensusModel

/-!
# First-Order Directed Opinion Dynamics and Direct Z-Control

Under standard Lean axioms, application of direct Z-control to first-order multi-agent opinion
dynamics with directed, weight-balanced, state-dependent interaction matrices constructed from a
symmetric radial influence kernel `\phi : [0, \infty) \to (0, 1]` perturbed along a directed
`N`-cycle, together with the smoothed generalized Hegselmann–Krause influence kernel built from
`Real.sigmoid`.

## Main declarations

- `opinionCycleSkew`, `transpose_opinionCycleSkew`, `sum_opinionCycleSkew_row`,
  `sum_opinionCycleSkew_col`, `isWeightBalanced_opinionCycleSkew`, `opinionCycleSkew_eq_piecewise`
- `cyclePrev`, `opinionEpsilon`, `opinionEpsilon_le_mul_cyclePrev`, `opinionEpsilon_eq_mul_min`,
  `opinionEpsilon_pos`
- `opinionWeightMatrix`, `isNonnegWeightMatrix_opinionWeightMatrix`, `opinionWeightMatrix_pos`,
  `isStronglyConnected_opinionWeightMatrix`, `outWeight_opinionWeightMatrix`,
  `inWeight_opinionWeightMatrix`, `isWeightBalanced_opinionWeightMatrix`,
  `opinionWeightMatrix_sub_symm_succ`, `not_isSymm_opinionWeightMatrix`
- `smoothedHKInfluence`, `smoothedHKInfluence_zero_right`, `smoothedHKInfluence_pos`,
  `strictAnti_smoothedHKInfluence`, `strictAntiOn_smoothedHKInfluence`,
  `smoothedHKInfluence_mem_Ioc`
- `opinionDirectZControl`, `opinion_directZControl_consensus`,
  `smoothedHKOpinionMatrix_properties`, `smoothedHKOpinionKernel_range_and_matrix_properties`,
  `smoothedHKOpinion_directZControl_consensus`, `smoothedHKOpinion_ten_agent_plane_witness`

## Source correspondence

Corresponds to `arXiv:2511.19252v1`, Section 4.1 ("First-Order Opinion Dynamics Model"):
- Equation `(4.1)` (`\eqref{abm}`) and symmetric radial interaction
  `\phi_{ij}(x) = \phi(\|x_i - x_j\|)`: modeled via `IsKthOrderConsensusSol` and
  `IsDirectControlledSol` at order index `k = 0` (`Fin 1`).
- Equation `(4.2)` (`\eqref{eq:epsilon1st}`): `cyclePrev`, `opinionEpsilon`,
  `opinionEpsilon_le_mul_cyclePrev`, `opinionEpsilon_eq_mul_min`, `opinionEpsilon_pos`.
- Directed-cycle skew-symmetric matrix `S = (s_{ij})` (p. 6): `opinionCycleSkew`,
  `transpose_opinionCycleSkew`, `sum_opinionCycleSkew_row`, `sum_opinionCycleSkew_col`,
  `opinionCycleSkew_eq_piecewise` (exact entrywise match for `3 ≤ N`, while
  `opinionCycleSkew 2 = 0` resolves the `N = 2` overlap between `(1, N)` and `(1, 2)`).
- Directed interaction weights `a_{ij}(x) = \phi_{ij}(x) + \varepsilon(x) s_{ij}`, nonnegativity,
  row/column sum equality, weight balance, and directed asymmetry
  `a_{i,i+1} - a_{i+1,i} = 2\varepsilon` (pp. 6–7): `opinionWeightMatrix`,
  `isNonnegWeightMatrix_opinionWeightMatrix`, `outWeight_opinionWeightMatrix`,
  `inWeight_opinionWeightMatrix`, `isWeightBalanced_opinionWeightMatrix`,
  `opinionWeightMatrix_sub_symm_succ`, `not_isSymm_opinionWeightMatrix`.
- Direct Z-control law for opinion dynamics (p. 7, specializing `\eqref{eq:direct-control}` with
  `opinionCycleSkew` for the perturbation matrix written `k_{ij}` in the display on p. 7):
  `opinionDirectZControl`, `opinion_directZControl_consensus`,
  `smoothedHKOpinion_directZControl_consensus`.
- Smoothed generalized Hegselmann–Krause influence function via `Real.sigmoid` and `N = 10`,
  `d = 2`, `\beta = 4/5`, `\alpha = 5`, `\lambda = 1` benchmark regime (p. 7):
  `smoothedHKInfluence`, `smoothedHKInfluence_mem_Ioc`, `smoothedHKOpinionMatrix_properties`,
  `smoothedHKOpinionKernel_range_and_matrix_properties`,
  `smoothedHKOpinion_ten_agent_plane_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_19252

open scoped Matrix

/-! ### 1. Directed-Cycle Skew-Symmetric Matrix `S` and Cyclic Predecessor -/

section CycleSkew

/-- Directed-cycle skew-symmetric matrix on `Fin N`, assigning `+1` to forward modular edges
`j ≡ i + 1 (mod N)` and `-1` to backward modular edges `i ≡ j + 1 (mod N)`. -/
def opinionCycleSkew (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
      (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0)

theorem opinionCycleSkew_def (N : ℕ) :
    opinionCycleSkew N =
      Matrix.of fun i j : Fin N ↦
        (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
          (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := rfl

@[simp, grind =]
theorem opinionCycleSkew_apply (N : ℕ) (i j : Fin N) :
    opinionCycleSkew N i j =
      (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
        (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := rfl

/-- Every diagonal entry of `opinionCycleSkew N` vanishes. -/
theorem opinionCycleSkew_diag (N : ℕ) (i : Fin N) :
    opinionCycleSkew N i i = 0 := by
  simp [opinionCycleSkew_apply]

/-- `opinionCycleSkew N` is skew-symmetric (`Sᵀ = -S`) for every `N : ℕ`. -/
@[simp]
theorem transpose_opinionCycleSkew (N : ℕ) :
    (opinionCycleSkew N)ᵀ = -opinionCycleSkew N := by
  ext i j
  simp [opinionCycleSkew_apply]

theorem opinionCycleSkew_symm_neg (N : ℕ) (i j : Fin N) :
    opinionCycleSkew N j i = -opinionCycleSkew N i j := by
  simp [opinionCycleSkew_apply]

@[simp]
theorem opinionCycleSkew_two : opinionCycleSkew 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opinionCycleSkew_apply]

private lemma add_one_mod_eq {N : ℕ} (i : Fin N) :
    ((i : ℕ) + 1) % N = if (i : ℕ) + 1 < N then (i : ℕ) + 1 else 0 := by
  have hi := i.isLt
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : (i : ℕ) + 1 = N := by omega
    rw [heq, Nat.mod_self]

/-- Cyclic predecessor `(i - 1) mod N` on `Fin N`, mapping `0` to `N - 1` and `i > 0` to `i - 1`.
-/
def cyclePrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem cyclePrev_def {N : ℕ} [NeZero N] (i : Fin N) :
    cyclePrev i = ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

@[simp, grind =]
theorem val_cyclePrev {N : ℕ} [NeZero N] (i : Fin N) :
    ((cyclePrev i : Fin N) : ℕ) = ((i : ℕ) + N - 1) % N := rfl

/-- Explicit piecewise value of `cyclePrev i`: `N - 1` when `(i : ℕ) = 0`, and `(i : ℕ) - 1`
otherwise. -/
theorem val_cyclePrev_eq_ite {N : ℕ} [NeZero N] (i : Fin N) :
    ((cyclePrev i : Fin N) : ℕ) = if (i : ℕ) = 0 then N - 1 else (i : ℕ) - 1 := by
  have hN : 0 < N := NeZero.pos N
  have hi := i.isLt
  rw [val_cyclePrev]
  split_ifs with h0
  · rw [h0, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have hrew : (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N := by omega
    rw [hrew, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Modular predecessor equivalence: `(i : ℕ) = ((j : ℕ) + 1) % N` holds if and only if
`j = cyclePrev i`. -/
theorem eq_add_one_mod_iff_eq_cyclePrev {N : ℕ} [NeZero N] (i j : Fin N) :
    (i : ℕ) = ((j : ℕ) + 1) % N ↔ j = cyclePrev i := by
  have hN : 0 < N := NeZero.pos N
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.ext_iff, add_one_mod_eq, val_cyclePrev_eq_ite]
  split_ifs <;> omega

/-- Every row sum of `opinionCycleSkew N` vanishes. -/
theorem sum_opinionCycleSkew_row (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, opinionCycleSkew N i j = 0 := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have : NeZero N := ⟨hN.ne'⟩
  let jNext : Fin N := ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ hN⟩
  have hnext : ∀ j : Fin N, ((j : ℕ) = ((i : ℕ) + 1) % N) ↔ j = jNext := fun j ↦ by
    simp [jNext, Fin.ext_iff]
  simp_rw [opinionCycleSkew_apply, Finset.sum_sub_distrib, hnext,
    eq_add_one_mod_iff_eq_cyclePrev i]
  simp

/-- Every column sum of `opinionCycleSkew N` vanishes. -/
theorem sum_opinionCycleSkew_col (N : ℕ) (j : Fin N) :
    ∑ i : Fin N, opinionCycleSkew N i j = 0 := by
  have hterm : ∀ i : Fin N, opinionCycleSkew N i j = -opinionCycleSkew N j i :=
    fun i ↦ opinionCycleSkew_symm_neg N j i
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib,
    sum_opinionCycleSkew_row, neg_zero]

@[simp]
theorem outWeight_opinionCycleSkew (N : ℕ) (i : Fin N) :
    (opinionCycleSkew N).outWeight i = 0 := by
  rw [Matrix.outWeight_def, sum_opinionCycleSkew_row]

@[simp]
theorem inWeight_opinionCycleSkew (N : ℕ) (i : Fin N) :
    (opinionCycleSkew N).inWeight i = 0 := by
  rw [Matrix.inWeight_def, sum_opinionCycleSkew_col]

/-- `opinionCycleSkew N` is weight-balanced for every `N : ℕ`. -/
theorem isWeightBalanced_opinionCycleSkew (N : ℕ) :
    (opinionCycleSkew N).IsWeightBalanced := by
  rw [Matrix.isWeightBalanced_iff]
  intro i
  rw [outWeight_opinionCycleSkew, inWeight_opinionCycleSkew]

/-- For `3 ≤ N`, `opinionCycleSkew N` coincides entry-for-entry with the `5`-branch piecewise
directed-cycle definition (`s_{0, N-1} = -1`, `s_{N-1, 0} = 1`, `s_{i, i+1} = 1`,
`s_{i, i-1} = -1`, and `0` otherwise). -/
theorem opinionCycleSkew_eq_piecewise {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    opinionCycleSkew N i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = N - 1 then -1
      else if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then 1
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else if (i : ℕ) = (j : ℕ) + 1 then -1
      else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [opinionCycleSkew_apply, add_one_mod_eq i, add_one_mod_eq j]
  split_ifs <;> first | omega | norm_num

end CycleSkew

/-! ### 2. Perturbation `\varepsilon(x)` and Directed Weight-Balanced Opinion Matrix `A(x)` -/

section OpinionWeights

variable {N : ℕ} [NeZero N] {E : Type*} [SeminormedAddCommGroup E]

/-- Directed cycle perturbation amplitude
`β * inf'_{i : Fin N} φ ‖x i - x (cyclePrev i)‖` scaling the minimum interaction strength along
consecutive cycle pairs `(2, 1), ..., (N, N - 1), (1, N)`. -/
noncomputable def opinionEpsilon (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) : ℝ :=
  β * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ φ ‖x i - x (cyclePrev i)‖)

theorem opinionEpsilon_def (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) :
    opinionEpsilon β φ x =
      β * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ φ ‖x i - x (cyclePrev i)‖) :=
  rfl

/-- For `0 ≤ β`, `opinionEpsilon β φ x` is bounded above by `β * φ ‖x i - x (cyclePrev i)‖` at
every agent `i : Fin N`. -/
theorem opinionEpsilon_le_mul_cyclePrev {β : ℝ} (hβ : 0 ≤ β) (φ : ℝ → ℝ) (x : Fin N → E)
    (i : Fin N) :
    opinionEpsilon β φ x ≤ β * φ ‖x i - x (cyclePrev i)‖ := by
  rw [opinionEpsilon_def]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hβ

/-- Explicit decomposition of `opinionEpsilon` for `2 ≤ N` into the minimum over interior adjacent
pairs `i ≥ 1` (`(i, i - 1)`) and the wrap-around pair `(0, N - 1)`. -/
theorem opinionEpsilon_eq_mul_min (hN : 2 ≤ N) (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) :
    opinionEpsilon β φ x =
      β * min ((Finset.univ.erase (0 : Fin N)).inf'
        ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
        (fun i : Fin N ↦ φ ‖x i - x (cyclePrev i)‖))
        (φ ‖x 0 - x ⟨N - 1, by have := NeZero.pos N; omega⟩‖) := by
  have hprev0 : cyclePrev (0 : Fin N) = ⟨N - 1, by have := NeZero.pos N; omega⟩ := by
    ext
    rw [val_cyclePrev_eq_ite]
    simp
  rw [opinionEpsilon_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_min (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)) ?_
    rw [← hprev0]
    exact Finset.inf'_le _ (Finset.mem_univ 0)
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [hprev0]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩))

/-- Nonnegativity of `opinionEpsilon β φ x` for `0 ≤ β` and nonnegative `φ` on `[0, ∞)`. -/
theorem opinionEpsilon_nonneg {β : ℝ} (hβ : 0 ≤ β) {φ : ℝ → ℝ}
    (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) (x : Fin N → E) :
    0 ≤ opinionEpsilon β φ x := by
  rw [opinionEpsilon_def]
  refine mul_nonneg hβ ?_
  rw [Finset.le_inf'_iff]
  intro i _
  exact hφ _ (norm_nonneg _)

/-- Strict positivity of `opinionEpsilon β φ x` for `0 < β` and strictly positive `φ` on `[0, ∞)`.
-/
theorem opinionEpsilon_pos {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : ∀ r, 0 ≤ r → 0 < φ r) (x : Fin N → E) :
    0 < opinionEpsilon β φ x := by
  rw [opinionEpsilon_def]
  refine mul_pos hβ ?_
  rw [Finset.lt_inf'_iff]
  intro i _
  exact hφ _ (norm_nonneg _)

/-- Directed opinion interaction weight matrix
`a_{ij}(x) = φ ‖x i - x j‖ + opinionEpsilon β φ x * opinionCycleSkew N i j`. -/
noncomputable def opinionWeightMatrix (β : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ φ ‖x i - x j‖ + opinionEpsilon β φ x * opinionCycleSkew N i j

theorem opinionWeightMatrix_def (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) :
    opinionWeightMatrix β φ x =
      Matrix.of fun i j : Fin N ↦ φ ‖x i - x j‖ + opinionEpsilon β φ x * opinionCycleSkew N i j :=
  rfl

@[simp, grind =]
theorem opinionWeightMatrix_apply (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) (i j : Fin N) :
    opinionWeightMatrix β φ x i j =
      φ ‖x i - x j‖ + opinionEpsilon β φ x * opinionCycleSkew N i j := rfl

/-- For `β ∈ [0, 1]` and `φ ≥ 0` on `[0, ∞)`, every entry of `opinionWeightMatrix β φ x` is
nonnegative (`IsNonnegWeightMatrix`). -/
theorem isNonnegWeightMatrix_opinionWeightMatrix {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) (x : Fin N → E) :
    (opinionWeightMatrix β φ x).IsNonnegWeightMatrix := by
  rw [Matrix.isNonnegWeightMatrix_iff]
  intro i j
  have hε0 : 0 ≤ opinionEpsilon β φ x := opinionEpsilon_nonneg hβ0 hφ x
  have hφij : 0 ≤ φ ‖x i - x j‖ := hφ _ (norm_nonneg _)
  rw [opinionWeightMatrix_apply, opinionCycleSkew_apply]
  by_cases hprev : (i : ℕ) = ((j : ℕ) + 1) % N
  · have hj : j = cyclePrev i := (eq_add_one_mod_iff_eq_cyclePrev i j).mp hprev
    have hε_le : opinionEpsilon β φ x ≤ φ ‖x i - x j‖ := by
      have h1 := opinionEpsilon_le_mul_cyclePrev hβ0 φ x i
      rw [← hj] at h1
      nlinarith
    have hskew_ge : -1 ≤
        (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
          (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    nlinarith
  · have hskew_nn : 0 ≤
        (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
          (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := by
      simp only [hprev, ↓reduceIte]
      split_ifs <;> norm_num
    nlinarith

/-- For `0 ≤ β`, `β < 1`, and strictly positive `φ > 0` on `[0, ∞)`, every entry of
`opinionWeightMatrix β φ x` is strictly positive. -/
theorem opinionWeightMatrix_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ r → 0 < φ r) (x : Fin N → E) (i j : Fin N) :
    0 < opinionWeightMatrix β φ x i j := by
  have hε0 : 0 ≤ opinionEpsilon β φ x :=
    opinionEpsilon_nonneg hβ0 (fun r hr ↦ (hφ r hr).le) x
  have hφij : 0 < φ ‖x i - x j‖ := hφ _ (norm_nonneg _)
  rw [opinionWeightMatrix_apply, opinionCycleSkew_apply]
  by_cases hprev : (i : ℕ) = ((j : ℕ) + 1) % N
  · have hj : j = cyclePrev i := (eq_add_one_mod_iff_eq_cyclePrev i j).mp hprev
    have hε_lt : opinionEpsilon β φ x < φ ‖x i - x j‖ := by
      have h1 := opinionEpsilon_le_mul_cyclePrev hβ0 φ x i
      rw [← hj] at h1
      nlinarith
    have hskew_ge : -1 ≤
        (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
          (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    nlinarith
  · have hskew_nn : 0 ≤
        (if (j : ℕ) = ((i : ℕ) + 1) % N then (1 : ℝ) else 0) -
          (if (i : ℕ) = ((j : ℕ) + 1) % N then (1 : ℝ) else 0) := by
      simp only [hprev, ↓reduceIte]
      split_ifs <;> norm_num
    nlinarith

/-- For `0 ≤ β`, `β < 1`, and `φ > 0` on `[0, ∞)`, `opinionWeightMatrix β φ x` is strongly
connected. -/
theorem isStronglyConnected_opinionWeightMatrix {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ r → 0 < φ r) (x : Fin N → E) :
    (opinionWeightMatrix β φ x).IsStronglyConnected := by
  rw [Matrix.isStronglyConnected_iff]
  intro i j
  exact Relation.ReflTransGen.single
    ((Matrix.supportDigraph_adj _ i j).mpr (opinionWeightMatrix_pos hβ0 hβ1 hφ x i j))

/-- Out-weight (row sum) of `opinionWeightMatrix β φ x`: the cycle perturbation cancels, leaving
`∑ j, φ ‖x i - x j‖`. -/
theorem outWeight_opinionWeightMatrix (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) (i : Fin N) :
    (opinionWeightMatrix β φ x).outWeight i = ∑ j, φ ‖x i - x j‖ := by
  simp_rw [Matrix.outWeight_def, opinionWeightMatrix_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_opinionCycleSkew_row, mul_zero, add_zero]

/-- In-weight (column sum) of `opinionWeightMatrix β φ x`: symmetry of `‖x j - x i‖ = ‖x i - x j‖`
and zero column sums of `opinionCycleSkew N` yield `∑ j, φ ‖x i - x j‖`. -/
theorem inWeight_opinionWeightMatrix (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) (i : Fin N) :
    (opinionWeightMatrix β φ x).inWeight i = ∑ j, φ ‖x i - x j‖ := by
  simp_rw [Matrix.inWeight_def, opinionWeightMatrix_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_opinionCycleSkew_col, mul_zero, add_zero, norm_sub_rev (x _) (x i)]

/-- `opinionWeightMatrix β φ x` is unconditionally weight-balanced for every `β`, `φ`, and `x`. -/
theorem isWeightBalanced_opinionWeightMatrix (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E) :
    (opinionWeightMatrix β φ x).IsWeightBalanced := by
  rw [Matrix.isWeightBalanced_iff]
  intro i
  rw [outWeight_opinionWeightMatrix, inWeight_opinionWeightMatrix]

/-- Directed asymmetry along consecutive agents: for `3 ≤ N` and `(i : ℕ) + 1 < N`,
`a_{i, i+1}(x) - a_{i+1, i}(x) = 2 * opinionEpsilon β φ x`. -/
theorem opinionWeightMatrix_sub_symm_succ (hN : 3 ≤ N) (β : ℝ) (φ : ℝ → ℝ) (x : Fin N → E)
    (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    opinionWeightMatrix β φ x i ⟨(i : ℕ) + 1, hi⟩ -
      opinionWeightMatrix β φ x ⟨(i : ℕ) + 1, hi⟩ i =
        2 * opinionEpsilon β φ x := by
  have h1 : opinionCycleSkew N i ⟨(i : ℕ) + 1, hi⟩ = 1 := by
    rw [opinionCycleSkew_eq_piecewise hN]
    simp only
    split_ifs <;> first | omega | rfl
  have h2 : opinionCycleSkew N ⟨(i : ℕ) + 1, hi⟩ i = -1 := by
    rw [opinionCycleSkew_eq_piecewise hN]
    simp only
    split_ifs <;> first | omega | rfl
  rw [opinionWeightMatrix_apply, opinionWeightMatrix_apply,
    norm_sub_rev (x ⟨(i : ℕ) + 1, hi⟩) (x i), h1, h2]
  ring

/-- Whenever `3 ≤ N` and `0 < opinionEpsilon β φ x`, `opinionWeightMatrix β φ x` is non-symmetric
(`¬ IsSymm`), defining a genuinely directed weight-balanced interaction network. -/
theorem not_isSymm_opinionWeightMatrix (hN : 3 ≤ N) {β : ℝ} {φ : ℝ → ℝ} {x : Fin N → E}
    (hε : 0 < opinionEpsilon β φ x) :
    ¬ (opinionWeightMatrix β φ x).IsSymm := by
  intro hsymm
  let i0 : Fin N := ⟨0, by omega⟩
  have h01 : (i0 : ℕ) + 1 < N := by simp [i0]; omega
  have heq : opinionWeightMatrix β φ x ⟨(i0 : ℕ) + 1, h01⟩ i0 =
      opinionWeightMatrix β φ x i0 ⟨(i0 : ℕ) + 1, h01⟩ := hsymm.apply i0 ⟨(i0 : ℕ) + 1, h01⟩
  have hdiff := opinionWeightMatrix_sub_symm_succ hN β φ x i0 h01
  linarith

end OpinionWeights

/-! ### 3. Smoothed Generalized Hegselmann–Krause Influence Kernel -/

section SmoothedHKKernel

/-- Smoothed generalized Hegselmann–Krause influence kernel on `[0, ∞)`, defined via
`Real.sigmoid` by `(1 - Real.sigmoid (α * (r - 1))) / (1 - Real.sigmoid (-α))`. -/
noncomputable def smoothedHKInfluence (α r : ℝ) : ℝ :=
  (1 - Real.sigmoid (α * (r - 1))) / (1 - Real.sigmoid (-α))

theorem smoothedHKInfluence_def (α r : ℝ) :
    smoothedHKInfluence α r =
      (1 - Real.sigmoid (α * (r - 1))) / (1 - Real.sigmoid (-α)) := rfl

/-- Equivalent quotient representation `Real.sigmoid (-(α * (r - 1))) / Real.sigmoid α` obtained
from `Real.sigmoid_neg`. -/
theorem smoothedHKInfluence_eq_sigmoid_div (α r : ℝ) :
    smoothedHKInfluence α r = Real.sigmoid (-(α * (r - 1))) / Real.sigmoid α := by
  rw [smoothedHKInfluence_def, ← Real.sigmoid_neg (α * (r - 1)), ← Real.sigmoid_neg (-α), neg_neg]

/-- Explicit exponential formula `(1 - 1 / (1 + exp (-(α * (r - 1))))) / (1 - 1 / (1 + exp α))`
for `smoothedHKInfluence α r`. -/
theorem smoothedHKInfluence_eq_exp (α r : ℝ) :
    smoothedHKInfluence α r =
      (1 - 1 / (1 + Real.exp (-(α * (r - 1))))) / (1 - 1 / (1 + Real.exp α)) := by
  rw [smoothedHKInfluence_def, Real.sigmoid_def, Real.sigmoid_def, neg_neg, one_div, one_div]

/-- At zero distance `r = 0`, `smoothedHKInfluence α 0 = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem smoothedHKInfluence_zero_right (α : ℝ) :
    smoothedHKInfluence α 0 = 1 := by
  have hpos : 0 < 1 - Real.sigmoid (-α) := sub_pos.mpr (Real.sigmoid_lt_one (-α))
  simp [smoothedHKInfluence_def, div_self hpos.ne']

/-- `smoothedHKInfluence α r` is strictly positive for all `α, r : ℝ`. -/
theorem smoothedHKInfluence_pos (α r : ℝ) :
    0 < smoothedHKInfluence α r := by
  rw [smoothedHKInfluence_eq_sigmoid_div]
  exact div_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _)

/-- For `0 < α`, `r ↦ smoothedHKInfluence α r` is strictly decreasing on `ℝ`. -/
theorem strictAnti_smoothedHKInfluence {α : ℝ} (hα : 0 < α) :
    StrictAnti (smoothedHKInfluence α) := by
  intro r₁ r₂ hr
  have hden : 0 < Real.sigmoid α := Real.sigmoid_pos α
  have hnum : Real.sigmoid (-(α * (r₂ - 1))) < Real.sigmoid (-(α * (r₁ - 1))) :=
    Real.sigmoid_strictMono (by nlinarith)
  rw [smoothedHKInfluence_eq_sigmoid_div, smoothedHKInfluence_eq_sigmoid_div]
  exact div_lt_div_of_pos_right hnum hden

/-- For `0 < α`, `smoothedHKInfluence α` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_smoothedHKInfluence {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (smoothedHKInfluence α) (Set.Ici 0) :=
  (strictAnti_smoothedHKInfluence hα).strictAntiOn (Set.Ici 0)

/-- For `0 < α` and `0 ≤ r`, `smoothedHKInfluence α r ≤ 1`. -/
theorem smoothedHKInfluence_le_one {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    smoothedHKInfluence α r ≤ 1 := by
  simpa only [smoothedHKInfluence_zero_right] using
    (strictAnti_smoothedHKInfluence hα).antitone hr

/-- For `0 < α`, `smoothedHKInfluence α` maps `[0, ∞)` into `Set.Ioc 0 1` (`(0, 1]`). -/
theorem smoothedHKInfluence_mem_Ioc {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    smoothedHKInfluence α r ∈ Set.Ioc 0 1 :=
  ⟨smoothedHKInfluence_pos α r, smoothedHKInfluence_le_one hα hr⟩

end SmoothedHKKernel

/-! ### 4. Direct Z-Control for First-Order Opinion Dynamics and `N = 10`, `d = 2` Benchmark -/

section ControlledOpinionDynamics

/-- Direct Z-control feedback law specialized to the first-order directed opinion dynamics model:
`u_i(x) = -lam • (x_i - agentMean x) - ∑ j, opinionWeightMatrix β φ x i j • (x_j - x_i)`. -/
noncomputable def opinionDirectZControl {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam β : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → E) (i : Fin N) : E :=
  directZControl lam (opinionWeightMatrix β φ x) x i

theorem opinionDirectZControl_def {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam β : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → E) (i : Fin N) :
    opinionDirectZControl lam β φ x i =
      directZControl lam (opinionWeightMatrix β φ x) x i := rfl

/-- Explicit agentwise expansion of `opinionDirectZControl` into the mean-damping term and the
perturbed pairwise interaction sum. -/
theorem opinionDirectZControl_apply {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam β : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → E) (i : Fin N) :
    opinionDirectZControl lam β φ x i =
      -lam • (x i - agentMean x) -
        ∑ j, (φ ‖x i - x j‖ + opinionEpsilon β φ x * opinionCycleSkew N i j) • (x j - x i) := by
  rw [opinionDirectZControl_def, directZControl_apply]
  simp_rw [opinionWeightMatrix_apply]

/-- Structural properties of the smoothed Hegselmann–Krause directed opinion matrix on
`EuclideanSpace ℝ (Fin d)`: for `3 ≤ N`, `β ∈ (0, 1)`, and any smoothness parameter `α : ℝ`, every
opinion profile induces a strictly positive perturbation `opinionEpsilon > 0` and a nonnegative,
weight-balanced, strongly connected, genuinely directed (`¬ IsSymm`) interaction matrix. -/
theorem smoothedHKOpinionMatrix_properties {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (α : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 < opinionEpsilon β (smoothedHKInfluence α) x ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsNonnegWeightMatrix ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsWeightBalanced ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsStronglyConnected ∧
      ¬ (opinionWeightMatrix β (smoothedHKInfluence α) x).IsSymm := by
  have hφ_pos : ∀ r, 0 ≤ r → 0 < smoothedHKInfluence α r :=
    fun r _ ↦ smoothedHKInfluence_pos α r
  have hε : 0 < opinionEpsilon β (smoothedHKInfluence α) x :=
    opinionEpsilon_pos hβ.1 hφ_pos x
  exact ⟨hε,
    fun i j ↦ (opinionWeightMatrix_pos hβ.1.le hβ.2 hφ_pos x i j).le,
    isWeightBalanced_opinionWeightMatrix β (smoothedHKInfluence α) x,
    isStronglyConnected_opinionWeightMatrix hβ.1.le hβ.2 hφ_pos x,
    not_isSymm_opinionWeightMatrix hN hε⟩

/-- Combined kernel-range and directed weight-balance theorem for `0 < α`: `smoothedHKInfluence α`
maps `[0, ∞)` into `(0, 1]` (`Set.Ioc 0 1`), and for `3 ≤ N` and `β ∈ (0, 1)` the induced
`opinionWeightMatrix` is nonnegative, weight-balanced, strongly connected, and non-symmetric. -/
theorem smoothedHKOpinionKernel_range_and_matrix_properties {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    {β α : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hα : 0 < α)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∀ r, 0 ≤ r → smoothedHKInfluence α r ∈ Set.Ioc 0 1) ∧
      0 < opinionEpsilon β (smoothedHKInfluence α) x ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsNonnegWeightMatrix ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsWeightBalanced ∧
      (opinionWeightMatrix β (smoothedHKInfluence α) x).IsStronglyConnected ∧
      ¬ (opinionWeightMatrix β (smoothedHKInfluence α) x).IsSymm :=
  ⟨fun _ hr ↦ smoothedHKInfluence_mem_Ioc hα hr,
    smoothedHKOpinionMatrix_properties hN hβ α x⟩

/-- Direct Z-control exponential consensus for the first-order directed opinion dynamics model on
any real normed space `E` and radial influence kernel `φ : ℝ → ℝ`: for `0 < lam`, every controlled
solution preserves the mean opinion `agentMean (x 0 t) = agentMean (x 0 0)`, satisfies
`d/dt e_i = -lam • e_i`, exhibits exact exponential error decay `e_i(t) = exp (-lam * t) • e_i(0)`
and parameter decay `consensusParam (x 0 t) = exp (-2 * lam * t) * consensusParam (x 0 0)`, and
achieves consensus. -/
theorem opinion_directZControl_consensus {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {lam β : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    {x : Fin 1 → ℝ → Fin N → E}
    (hx : IsDirectControlledSol (opinionWeightMatrix β φ)
      (fun t ↦ opinionDirectZControl lam β φ (x 0 t)) x) :
    (∀ t : ℝ, agentMean (x 0 t) = agentMean (x 0 0)) ∧
      (∀ (t : ℝ) (i : Fin N), HasDerivAt (fun s ↦ topConsensusError (x 0) s i)
        (-lam • topConsensusError (x 0) t i) t) ∧
      (∀ (t : ℝ) (i : Fin N), topConsensusError (x 0) t i =
        Real.exp (-lam * t) • topConsensusError (x 0) 0 i) ∧
      (∀ t : ℝ, consensusParam (x 0 t) = Real.exp (-2 * lam * t) * consensusParam (x 0 0)) ∧
      AchievesTopConsensus (x 0) ∧
      Filter.Tendsto (fun t ↦ consensusParam (x 0 t)) Filter.atTop (nhds 0) := by
  have hbal : ∀ t : ℝ, (opinionWeightMatrix β φ (x 0 t)).IsWeightBalanced :=
    fun t ↦ isWeightBalanced_opinionWeightMatrix β φ (x 0 t)
  have hlast : (0 : Fin 1) = Fin.last 0 := rfl
  have hu : (fun t ↦ opinionDirectZControl lam β φ (x 0 t)) =
      fun t ↦ directZControl lam (opinionWeightMatrix β φ (x 0 t)) (x (Fin.last 0) t) := by
    ext t i
    rw [opinionDirectZControl_def, hlast]
  have hx' : IsDirectControlledSol (opinionWeightMatrix β φ)
      (fun t ↦ directZControl lam (opinionWeightMatrix β φ (x 0 t)) (x (Fin.last 0) t)) x := by
    rwa [← hu]
  rw [hlast]
  exact ⟨agentMean_top_eq_initial_of_directZControl hx' hbal,
    hasDerivAt_topConsensusError_of_directZControl hx' hbal,
    topConsensusError_eq_exp_smul_of_directZControl hx' hbal,
    consensusParam_eq_exp_mul_initial_of_directZControl hx' hbal,
    achievesTopConsensus_of_directZControl hlam hx' hbal,
    tendsto_consensusParam_of_directZControl hlam hx' hbal⟩

/-- Direct Z-control exponential consensus for the first-order smoothed Hegselmann–Krause directed
opinion dynamics on `EuclideanSpace ℝ (Fin d)`: for `0 < lam`, every controlled solution preserves
the mean opinion `agentMean (x 0 t) = agentMean (x 0 0)`, satisfies `d/dt e_i = -lam • e_i`,
exhibits exact exponential error decay `e_i(t) = exp (-lam * t) • e_i(0)` and parameter decay
`consensusParam (x 0 t) = exp (-2 * lam * t) * consensusParam (x 0 0)`, and achieves consensus. -/
theorem smoothedHKOpinion_directZControl_consensus {N d : ℕ} [NeZero N]
    {lam β α : ℝ} (hlam : 0 < lam)
    {x : Fin 1 → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsDirectControlledSol (opinionWeightMatrix β (smoothedHKInfluence α))
      (fun t ↦ opinionDirectZControl lam β (smoothedHKInfluence α) (x 0 t)) x) :
    (∀ t : ℝ, agentMean (x 0 t) = agentMean (x 0 0)) ∧
      (∀ (t : ℝ) (i : Fin N), HasDerivAt (fun s ↦ topConsensusError (x 0) s i)
        (-lam • topConsensusError (x 0) t i) t) ∧
      (∀ (t : ℝ) (i : Fin N), topConsensusError (x 0) t i =
        Real.exp (-lam * t) • topConsensusError (x 0) 0 i) ∧
      (∀ t : ℝ, consensusParam (x 0 t) = Real.exp (-2 * lam * t) * consensusParam (x 0 0)) ∧
      AchievesTopConsensus (x 0) ∧
      Filter.Tendsto (fun t ↦ consensusParam (x 0 t)) Filter.atTop (nhds 0) :=
  opinion_directZControl_consensus hlam hx

/-- Concrete global trajectory witness in the paper's benchmark regime (`N = 10` agents in
`EuclideanSpace ℝ (Fin 2)`, `β = 4 / 5 ∈ (0, 1)`, `α = 5 > 0`, `lam = 1 > 0`): all matrix
hypotheses (nonnegativity, weight balance, strong connectivity, directed non-symmetry), non-zero
initial dispersion `0 < consensusParam (x 0 0)`, exact `IsDirectControlledSol` evolution, mean
conservation, and exponential opinion consensus hold simultaneously. -/
theorem smoothedHKOpinion_ten_agent_plane_witness :
    ∃ x : Fin 1 → ℝ → Fin 10 → EuclideanSpace ℝ (Fin 2),
      0 < consensusParam (x 0 0) ∧
      (∀ t : ℝ,
        (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5) (x 0 t)).IsNonnegWeightMatrix ∧
        (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5) (x 0 t)).IsWeightBalanced ∧
        (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5) (x 0 t)).IsStronglyConnected ∧
        ¬ (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5) (x 0 t)).IsSymm) ∧
      IsDirectControlledSol (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5))
        (fun t ↦ opinionDirectZControl 1 (4 / 5) (smoothedHKInfluence 5) (x 0 t)) x ∧
      (∀ t : ℝ, agentMean (x 0 t) = agentMean (x 0 0)) ∧
      AchievesTopConsensus (x 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let v₀ : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (i : ℝ) • e₀
  let x : Fin 1 → ℝ → Fin 10 → EuclideanSpace ℝ (Fin 2) := directZTrajectory 0 1 v₀
  have hsol₀ := isDirectControlledSol_directZTrajectory 0 one_ne_zero
    (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5)) v₀
  have hu : (fun t ↦ directZControl 1 (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5) (x 0 t))
        (x (Fin.last 0) t)) =
      fun t ↦ opinionDirectZControl 1 (4 / 5) (smoothedHKInfluence 5) (x 0 t) := by
    ext t i
    rfl
  have hsol : IsDirectControlledSol (opinionWeightMatrix (4 / 5) (smoothedHKInfluence 5))
      (fun t ↦ opinionDirectZControl 1 (4 / 5) (smoothedHKInfluence 5) (x 0 t)) x := by
    rwa [← hu]
  have hcons := smoothedHKOpinion_directZControl_consensus zero_lt_one hsol
  refine ⟨x, ?_, fun t ↦ ?_, hsol, hcons.1, hcons.2.2.2.2.1⟩
  · have hx0 : x 0 0 = v₀ := directZTrajectory_last_zero 0 1 v₀
    rw [hx0]
    refine lt_of_le_of_ne (consensusParam_nonneg v₀) fun h0 ↦ ?_
    have hall := (consensusParam_eq_zero_iff v₀).mp h0.symm
    have h01 : v₀ 0 = v₀ 1 := (hall 0).trans (hall 1).symm
    have hcoord : ((v₀ 0).ofLp 0 : ℝ) = (v₀ 1).ofLp 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h01
    norm_num [v₀, e₀] at hcoord
  · have hβ : (4 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hmat := smoothedHKOpinionMatrix_properties (by decide : 3 ≤ 10) hβ 5 (x 0 t)
    exact hmat.2

end ControlledOpinionDynamics

end Papers.arxiv_2511_19252
