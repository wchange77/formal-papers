module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Anastasios Kyrillidis,
   "i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery", arXiv:2112.04905 (v1),
   https://arxiv.org/abs/2112.04905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04905.Defs

/-!
# Hidden-Layer and Output-Residual Convergence of Two-Layer i-SpaSP

This module formalizes Section 5 and Appendix B.2–B.3 of `arXiv:2112.04905v1` (`i-SpaSP`),
establishing linear-rate hidden-representation and Frobenius output-residual convergence for the
iterative Sparse Structured Pruning algorithm on two-layer ReLU feed-forward networks:

1. **Appendix B.2 intermediate inequality counterexample**: `prune_full_ds_counterexample` exhibits
   a 3-neuron orthonormal-column instance (`W1 = I_3`, `H = [1, 1, 0]^T`, `s = 1`, `S = ∅`) where
   `‖μ(H) - μ(H)|_{S'}‖_2 = 1 > 0 = 2 ‖μ(H) - μ(H)|_{Ω^*}‖_2`, refuting the intermediate step
   `\eqref{eq:prune_full_ds}` in Appendix B.2 while Lemma 1 itself holds via the CoSaMP $s$-sparse
   projection optimality bound.
2. **One-step contraction and Lemma 1**:
   `iSpaSP_one_step_hidden_res_bound`, `iSpaSP_hidden_res_bound_sharp`, and
   `iSpaSP_hidden_res_bound` prove that for $s \ge 1$, $W^{(1)}$ satisfying RIP of order $4s$
   with $\delta_{4s} \le 0.1$, and $H = Z + E$ with $s$-row-sparse $Z$, each iteration contracts
   the hidden-representation column-sum error by $2/9 \le 0.444$, yielding
   $$\|\mu(H - H_{\mathcal{S}_t, :})\|_2 \le (0.444)^t \|\mu(H)\|_2 +
     \left(14 + \frac{7}{\sqrt{s}}\right)\|\mu(E)\|_1.$$
3. **Theorem 2**: `frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum`,
   `iSpaSP_vfrob_bound_of_nonneg`, and `iSpaSP_vfrob_bound` bound the Frobenius output residual
   $\|V_t\|_F = \|W^{(1)} H - W^{(1)}_{:, \mathcal{S}_t} H_{\mathcal{S}_t, :}\|_F$ by
   $\|W^{(1)}\|_F$ times the hidden-layer error bound of Lemma 1.

All declarations are proved under standard Lean axioms inside `namespace Papers.arxiv_2112_04905`.

## Main declarations

- `Papers.arxiv_2112_04905.prune_full_ds_counterexample`
- `Papers.arxiv_2112_04905.iSpaSP_one_step_hidden_res_bound`
- `Papers.arxiv_2112_04905.iSpaSP_hidden_res_bound_sharp`
- `Papers.arxiv_2112_04905.iSpaSP_hidden_res_bound`
- `Papers.arxiv_2112_04905.frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum`
- `Papers.arxiv_2112_04905.iSpaSP_vfrob_bound_of_nonneg`
- `Papers.arxiv_2112_04905.iSpaSP_vfrob_bound`

## Source correspondence

Corresponds to `i-SpaSP_l4dc2022.tex` (`arXiv:2112.04905v1`):
- Appendix B.2 `\label{eq:prune_full_ds}`: `prune_full_ds_counterexample`.
- Section 5 `\label{L:hidden_res}` and Appendix B.2 `\label{A:hidden_res_proof}`:
  `iSpaSP_one_step_hidden_res_bound`, `iSpaSP_hidden_res_bound_sharp`, `iSpaSP_hidden_res_bound`.
- Section 5 `\label{T:vfrob}` and Appendix B.3:
  `frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum`, `iSpaSP_vfrob_bound_of_nonneg`,
  `iSpaSP_vfrob_bound`.

## Formalization Notes

See `README.md#formalization-notes` regarding `\eqref{eq:prune_full_ds}` in Appendix B.2.
-/

public section

namespace Papers.arxiv_2112_04905

open Matrix
open PaperLib.Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Appendix B.2 intermediate inequality counterexample -/

section Counterexample

/-- Counterexample to the intermediate inequality `\eqref{eq:prune_full_ds}` in Appendix B.2 of
`arXiv:2112.04905v1`: for $W^{(1)} = I_3$, $H = [1, 1, 0]^\top \in \mathbb{R}^{3 \times 1}$,
$s = 1$, and $\mathcal{S} = \emptyset$, the $2s$-support is $\Omega^\star = \{0, 1\}$ with
$\|\mu(H) - \mu(H)|_{\Omega^\star}\|_2 = 0$, whereas $|\mathcal{S}'| \le 1$ forces
$\|\mu(H) - \mu(H)|_{\mathcal{S}'}\|_2 = 1 > 0$. -/
theorem prune_full_ds_counterexample :
    let W1 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let H : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1], ![0]]
    let Ω : Finset (Fin 3) :=
      sparseSupport (bestSparseApprox (2 * 1)
        (matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H ∅))))
    let ΩStar : Finset (Fin 3) := Ω ∪ ∅
    let S' : Finset (Fin 3) := iSpaSPStep 1 W1 H ∅
    SatisfiesRIPAssumption 1 W1 ∧
      (∃ W0 : Matrix (Fin 3) (Fin 3) ℝ, ∃ X : Matrix (Fin 3) (Fin 1) ℝ,
        twoLayerHidden W0 X = H) ∧
      (∃ Z E : Matrix (Fin 3) (Fin 1) ℝ, IsRowSparse 1 Z ∧ H = Z + E) ∧
      2 * vecL2Norm (matrixColSum H - vecRestrict ΩStar (matrixColSum H)) <
        vecL2Norm (matrixColSum H - vecRestrict S' (matrixColSum H)) := by
  dsimp only
  set W1 : Matrix (Fin 3) (Fin 3) ℝ := 1
  set H : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1], ![0]]
  set y : Fin 3 → ℝ :=
    matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H ∅))
  set Ω : Finset (Fin 3) := sparseSupport (bestSparseApprox (2 * 1) y)
  set ΩStar : Finset (Fin 3) := Ω ∪ ∅
  set S' : Finset (Fin 3) := iSpaSPStep 1 W1 H ∅
  refine ⟨satisfiesRIPAssumption_of_isOrthonormalCols Matrix.isOrthonormalCols_one 1,
    ⟨1, H, ?_⟩, ⟨Matrix.of ![![(1 : ℝ)], ![0], ![0]], Matrix.of ![![(0 : ℝ)], ![1], ![0]], ?_, ?_⟩,
    ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoLayerHidden_apply, NeuralNetwork.relu_def, H]
  · rw [isRowSparse_iff]
    have hsub : rowSupport (Matrix.of ![![(1 : ℝ)], ![0], ![0]]) ⊆ ({0} : Finset (Fin 3)) := by
      intro i hi
      rcases mem_rowSupport_iff.mp hi with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> simp at hj ⊢
    exact (Finset.card_le_card hsub).trans (by simp)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hy_eq : y = matrixColSum H := by
    ext i
    simp [y, W1, prunedLayerOutput_eq_mul_rowMask]
  have hcol0 : matrixColSum H 0 = 1 := by simp [matrixColSum_apply, H]
  have hcol1 : matrixColSum H 1 = 1 := by simp [matrixColSum_apply, H]
  have hcol2 : matrixColSum H 2 = 0 := by simp [matrixColSum_apply, H]
  have hΩ_sub : Ω ⊆ ({0, 1} : Finset (Fin 3)) := by
    intro i hi
    have hne : bestSparseApprox 2 y i ≠ 0 := mem_sparseSupport_iff.mp hi
    have hyi : y i ≠ 0 := by
      rw [← vecRestrict_sparseSupport_bestSparseApprox 2 y, vecRestrict_apply] at hne
      simpa [Ω, hi] using hne
    rw [hy_eq] at hyi
    fin_cases i
    · simp
    · simp
    · exact (hyi hcol2).elim
  have hΩ_eq : Ω = ({0, 1} : Finset (Fin 3)) := by
    refine Finset.eq_of_subset_of_card_le hΩ_sub ?_
    by_contra hlt
    have hcard_le1 : Ω.card ≤ 1 := by
      have : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      omega
    have htop := vecL2Norm_vecRestrict_le_sparseSupport_bestSparseApprox y
      (T := ({0, 1} : Finset (Fin 3))) (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2)
    have hsq : vecL2NormSq (vecRestrict ({0, 1} : Finset (Fin 3)) y) ≤
        vecL2NormSq (vecRestrict Ω y) := by
      rw [← sq_vecL2Norm, ← sq_vecL2Norm]
      exact pow_le_pow_left₀ (vecL2Norm_nonneg _) htop 2
    rw [vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict] at hsq
    have hlhs : (∑ j ∈ ({0, 1} : Finset (Fin 3)), y j ^ 2) = 2 := by
      rw [Finset.sum_pair (by decide), hy_eq, hcol0, hcol1]
      norm_num
    have hrhs : (∑ j ∈ Ω, y j ^ 2) ≤ 1 := by
      calc ∑ j ∈ Ω, y j ^ 2
        _ ≤ ∑ _j ∈ Ω, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
            have hj' := hΩ_sub hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
            rcases hj' with rfl | rfl
            · rw [hy_eq, hcol0]
              norm_num
            · rw [hy_eq, hcol1]
              norm_num
        _ = (Ω.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard_le1
    linarith
  have hlhs_zero : vecL2Norm (matrixColSum H - vecRestrict ΩStar (matrixColSum H)) = 0 := by
    rw [vecL2Norm_eq_zero_iff]
    ext i
    simp only [Pi.sub_apply, vecRestrict_apply, ΩStar, Finset.union_empty, hΩ_eq]
    fin_cases i
    · simp
    · simp
    · change (matrixColSum H 2 - if (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then
        matrixColSum H 2 else 0) = 0
      rw [hcol2]
      simp
  have hS'_card : S'.card ≤ 1 := card_iSpaSPStep_le 1 W1 H ∅
  have hnot_both : ¬ ((0 : Fin 3) ∈ S' ∧ (1 : Fin 3) ∈ S') := by
    rintro ⟨h0, h1⟩
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : (2 : ℕ) ≤ S'.card := by
      have : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      linarith [Finset.card_le_card hsub]
    omega
  have hrhs_ge_one : (1 : ℝ) ≤ vecL2Norm (matrixColSum H - vecRestrict S' (matrixColSum H)) := by
    have hsq_ge : (1 : ℝ) ≤ vecL2NormSq (matrixColSum H - vecRestrict S' (matrixColSum H)) := by
      rw [vecL2NormSq_def]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          0 ≤ ((matrixColSum H - vecRestrict S' (matrixColSum H)) j) ^ 2 :=
        fun _ _ ↦ sq_nonneg _
      by_cases h0 : (0 : Fin 3) ∈ S'
      · have h1 : (1 : Fin 3) ∉ S' := fun h1 ↦ hnot_both ⟨h0, h1⟩
        have hterm : ((matrixColSum H - vecRestrict S' (matrixColSum H)) 1) ^ 2 = 1 := by
          simp only [Pi.sub_apply, vecRestrict_apply, h1, ↓reduceIte, hcol1]
          ring
        exact hterm ▸ Finset.single_le_sum hnonneg (Finset.mem_univ (1 : Fin 3))
      · have hterm : ((matrixColSum H - vecRestrict S' (matrixColSum H)) 0) ^ 2 = 1 := by
          simp only [Pi.sub_apply, vecRestrict_apply, h0, ↓reduceIte, hcol0]
          ring
        exact hterm ▸ Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin 3))
    have hsqrt := Real.sqrt_le_sqrt hsq_ge
    rw [Real.sqrt_one, ← vecL2Norm_def] at hsqrt
    exact hsqrt
  rw [hlhs_zero, mul_zero]
  linarith

end Counterexample

/-! ### 2. One-step contraction and Lemma 1 -/

section HiddenResidualConvergence

variable {d_hid d_out B : Type*} [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]

private lemma y_eq_gram_add (W1 : Matrix d_out d_hid ℝ) (H Z E : Matrix d_hid B ℝ)
    (hH : H = Z + E) (S : Finset d_hid) :
    matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H S)) =
      W1ᵀ *ᵥ (W1 *ᵥ matrixColSum (Z - rowMask S Z)) +
        W1ᵀ *ᵥ (W1 *ᵥ matrixColSum (E - rowMask S E)) := by
  have hres : H - rowMask S H = (Z - rowMask S Z) + (E - rowMask S E) := by
    rw [hH, rowMask_add]
    abel
  rw [prunedLayerOutput_eq_mul_rowMask, ← Matrix.mul_sub, hres, matrixColSum_mul,
    matrixColSum_mul, matrixColSum_add, mulVec_add, mulVec_add]

private lemma vecL2Norm_vecRestrict_sdiff_le {n : Type*} [Fintype n] [DecidableEq n]
    (y : n → ℝ) {Δ Ω : Finset n} (hle : vecL2Norm (vecRestrict Δ y) ≤ vecL2Norm (vecRestrict Ω y)) :
    vecL2Norm (vecRestrict (Δ \ Ω) y) ≤ vecL2Norm (vecRestrict (Ω \ Δ) y) := by
  have hsq : vecL2NormSq (vecRestrict Δ y) ≤ vecL2NormSq (vecRestrict Ω y) := by
    rw [← sq_vecL2Norm, ← sq_vecL2Norm]
    exact pow_le_pow_left₀ (vecL2Norm_nonneg _) hle 2
  rw [vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict] at hsq
  have h1 : (∑ j ∈ Δ \ Ω, y j ^ 2) + ∑ j ∈ Δ ∩ Ω, y j ^ 2 = ∑ j ∈ Δ, y j ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Δ Ω), Finset.sdiff_union_inter]
  have h2 : (∑ j ∈ Ω \ Δ, y j ^ 2) + ∑ j ∈ Δ ∩ Ω, y j ^ 2 = ∑ j ∈ Ω, y j ^ 2 := by
    rw [Finset.inter_comm Δ Ω, ← Finset.sum_union (Finset.disjoint_sdiff_inter Ω Δ),
      Finset.sdiff_union_inter]
  have hsdiff_sq : vecL2NormSq (vecRestrict (Δ \ Ω) y) ≤ vecL2NormSq (vecRestrict (Ω \ Δ) y) := by
    rw [vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
    linarith
  rw [vecL2Norm_def, vecL2Norm_def]
  exact Real.sqrt_le_sqrt hsdiff_sq

private lemma vecL2Norm_sub_ge {n : Type*} [Fintype n] (a b : n → ℝ) :
    vecL2Norm a - vecL2Norm b ≤ vecL2Norm (a + b) := by
  refine sub_le_iff_le_add.mpr ?_
  have heq : a = (a + b) - b := by ext i; simp
  calc vecL2Norm a
    _ = vecL2Norm ((a + b) - b) := congrArg vecL2Norm heq
    _ ≤ vecL2Norm (a + b) + vecL2Norm b := vecL2Norm_sub_le (a + b) b

private lemma vecL2Norm_vecRestrict_mono {n : Type*} [Fintype n] [DecidableEq n]
    {I J : Finset n} (hIJ : I ⊆ J) (v : n → ℝ) :
    vecL2Norm (vecRestrict I v) ≤ vecL2Norm (vecRestrict J v) := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hIJ fun _ _ _ ↦ sq_nonneg _)

private lemma vecL2Norm_vecRestrict_compl_add_le {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (v : n → ℝ) :
    vecL2Norm (vecRestrict Sᶜ v) + vecL2Norm (vecRestrict S v) ≤ Real.sqrt 2 * vecL2Norm v := by
  have hsq : vecL2NormSq (vecRestrict S v) + vecL2NormSq (vecRestrict Sᶜ v) = vecL2NormSq v :=
    vecL2NormSq_vecRestrict_add_compl S v
  refine (sq_le_sq₀ (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, sq_vecL2Norm, ← hsq]
  nlinarith [sq_nonneg (vecL2Norm (vecRestrict Sᶜ v) - vecL2Norm (vecRestrict S v)),
    sq_vecL2Norm (vecRestrict Sᶜ v), sq_vecL2Norm (vecRestrict S v)]

private lemma vecL1Norm_vecRestrict_compl_le {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (v : n → ℝ) :
    vecL1Norm (vecRestrict Sᶜ v) ≤ vecL1Norm v := by
  rw [vecL1Norm_vecRestrict, vecL1NormOn_def, vecL1Norm_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

private lemma matrixColSum_sub_rowMask_eq_compl (S : Finset d_hid) (M : Matrix d_hid B ℝ) :
    matrixColSum (M - rowMask S M) = vecRestrict Sᶜ (matrixColSum M) := by
  ext i
  rw [matrixColSum_sub, matrixColSum_rowMask, Pi.sub_apply, vecRestrict_apply, vecRestrict_apply]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma vecL2Norm_vecRestrict_compl_R_le {s : ℕ} {δ : ℝ}
    {W1 : Matrix d_out d_hid ℝ} {R Ehat : Matrix d_hid B ℝ}
    (hs : 0 < s) (hW : W1.IsRestrictedIsometry (4 * s) δ) (hδ : δ ≤ 1 / 10)
    (hR : IsRowSparse s R) :
    let y := W1ᵀ *ᵥ (W1 *ᵥ matrixColSum R) + W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat)
    let Ω := sparseSupport (bestSparseApprox (2 * s) y)
    vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) ≤
      (2 * δ * vecL2Norm (matrixColSum R) +
        2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s))) / (1 - δ) := by
  dsimp only
  set y := W1ᵀ *ᵥ (W1 *ᵥ matrixColSum R) + W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat)
  set Ω := sparseSupport (bestSparseApprox (2 * s) y)
  set Δ := rowSupport R
  have hΔ_card : Δ.card ≤ s := isRowSparse_iff.mp hR
  have hΩ_card : Ω.card ≤ 2 * s := card_sparseSupport_bestSparseApprox_le (2 * s) y
  have hR_supp : ∀ j ∉ Δ, matrixColSum R j = 0 := by
    intro j hj
    rw [matrixColSum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ apply_eq_zero_of_notMem_rowSupport hj k
  have hW_2s : W1.IsRestrictedIsometry (2 * s) δ := hW.mono (by omega) le_rfl
  have hW_s : W1.IsRestrictedIsometry s δ := hW.mono (by omega) le_rfl
  have hE_bound : ∀ {J : Finset d_hid}, J.card ≤ 2 * s →
      vecL2Norm (vecRestrict J (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat))) ≤
        (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) := by
    intro J hJ
    have h1 := hW_2s.vecL2Norm_vecRestrict_transpose_mulVec_le hJ (W1 *ᵥ matrixColSum Ehat)
    have h2 := hW_2s.vecL2Norm_mulVec_le_shelling (by omega : 0 < 2 * s) (matrixColSum Ehat)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    have hsq_pos : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
    have h1d : 0 ≤ 1 + δ := by linarith [hW.delta_nonneg]
    calc vecL2Norm (vecRestrict J (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat)))
      _ ≤ Real.sqrt (1 + δ) * vecL2Norm (W1 *ᵥ matrixColSum Ehat) := h1
      _ ≤ Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) *
            (vecL2Norm (matrixColSum Ehat) +
              vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s))) :=
          mul_le_mul_of_nonneg_left h2 hsq_pos
      _ = (Real.sqrt (1 + δ) ^ 2) * (vecL2Norm (matrixColSum Ehat) +
            vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) := by ring
      _ = (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
            vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) := by rw [Real.sq_sqrt h1d]
  have hupp : vecL2Norm (vecRestrict (Ω \ Δ) y) ≤
      δ * vecL2Norm (matrixColSum R) +
        (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) := by
    have hunion_card : ((Ω \ Δ) ∪ Δ).card ≤ 4 * s := by
      have hu : (Ω \ Δ) ∪ Δ = Ω ∪ Δ := Finset.sdiff_union_self_eq_union
      rw [hu]
      exact (Finset.card_union_le Ω Δ).trans (by omega)
    have hR_term := hW.vecL2Norm_vecRestrict_gram_le_of_disjoint
      (Finset.disjoint_sdiff.symm : Disjoint (Ω \ Δ) Δ) hunion_card hR_supp
    have hE_term := hE_bound ((Finset.card_le_card (Finset.sdiff_subset : Ω \ Δ ⊆ Ω)).trans hΩ_card)
    rw [show vecRestrict (Ω \ Δ) y =
        vecRestrict (Ω \ Δ) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum R)) +
          vecRestrict (Ω \ Δ) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat)) from vecRestrict_add _ _ _]
    exact (vecL2Norm_add_le _ _).trans (add_le_add hR_term hE_term)
  have hR_split : matrixColSum R =
      vecRestrict (Δ \ Ω) (matrixColSum R) + vecRestrict (Δ ∩ Ω) (matrixColSum R) := by
    ext j
    simp only [Pi.add_apply, vecRestrict_apply, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hjΔ : j ∈ Δ
    · by_cases hjΩ : j ∈ Ω <;> simp [hjΔ, hjΩ]
    · simp only [hjΔ, false_and, ↓reduceIte, add_zero]
      exact hR_supp j hjΔ
  have hsdiff_eq_compl : vecRestrict (Δ \ Ω) (matrixColSum R) =
      vecRestrict Ωᶜ (matrixColSum R) := by
    ext j
    simp only [vecRestrict_apply, Finset.mem_sdiff, Finset.mem_compl]
    by_cases hjΩ : j ∈ Ω
    · simp [hjΩ]
    · by_cases hjΔ : j ∈ Δ
      · simp [hjΩ, hjΔ]
      · simp only [hjΩ, not_false_eq_true, hjΔ, ↓reduceIte]
        exact (hR_supp j hjΔ).symm
  have hlow : (1 - δ) * vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) -
      δ * vecL2Norm (matrixColSum R) -
      (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
        vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) ≤
      vecL2Norm (vecRestrict (Δ \ Ω) y) := by
    have hy_split : vecRestrict (Δ \ Ω) y =
        vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ \ Ω) (matrixColSum R))) +
          (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R))) +
            vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat))) := by
      have hmul : W1ᵀ *ᵥ (W1 *ᵥ matrixColSum R) =
          W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ \ Ω) (matrixColSum R)) +
            W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R)) := by
        conv_lhs => rw [hR_split, mulVec_add, mulVec_add]
      dsimp only [y]
      rw [hmul, vecRestrict_add, vecRestrict_add, add_assoc]
    have h1 := vecL2Norm_sub_ge
      (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ \ Ω) (matrixColSum R))))
      (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R))) +
        vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat)))
    rw [← hy_split] at h1
    have h2 : vecL2Norm (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R))) +
          vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat))) ≤
        vecL2Norm (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R)))) +
          vecL2Norm (vecRestrict (Δ \ Ω) (W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat))) :=
      vecL2Norm_add_le _ _
    have hdiag : (1 - δ) * vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) ≤
        vecL2Norm (vecRestrict (Δ \ Ω)
          (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ \ Ω) (matrixColSum R)))) := by
      rw [← hsdiff_eq_compl]
      exact hW_s.lower_bound_vecL2Norm_vecRestrict_gram
        ((Finset.card_le_card (Finset.sdiff_subset : Δ \ Ω ⊆ Δ)).trans hΔ_card)
        (u := vecRestrict (Δ \ Ω) (matrixColSum R))
        (fun j hj ↦ by rw [vecRestrict_apply]; exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim)
    have hoff_disj : Disjoint (Δ \ Ω) (Δ ∩ Ω) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_sdiff.mp hj1).2 (Finset.mem_inter.mp hj2).2
    have hoff_card : ((Δ \ Ω) ∪ (Δ ∩ Ω)).card ≤ s := by
      rw [Finset.sdiff_union_inter]
      exact hΔ_card
    have hoff : vecL2Norm (vecRestrict (Δ \ Ω)
          (W1ᵀ *ᵥ (W1 *ᵥ vecRestrict (Δ ∩ Ω) (matrixColSum R)))) ≤
        δ * vecL2Norm (matrixColSum R) :=
      (hW_s.vecL2Norm_vecRestrict_gram_le_of_disjoint hoff_disj hoff_card
        (u := vecRestrict (Δ ∩ Ω) (matrixColSum R))
        (fun j hj ↦ by
          rw [vecRestrict_apply]
          exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim)).trans
        (mul_le_mul_of_nonneg_left (vecL2Norm_vecRestrict_le _ _) hW.delta_nonneg)
    have hE_s := hE_bound
      (((Finset.card_le_card (Finset.sdiff_subset : Δ \ Ω ⊆ Δ)).trans hΔ_card).trans (by omega))
    linarith
  have hkey : vecL2Norm (vecRestrict (Δ \ Ω) y) ≤ vecL2Norm (vecRestrict (Ω \ Δ) y) :=
    vecL2Norm_vecRestrict_sdiff_le y
      (vecL2Norm_vecRestrict_le_sparseSupport_bestSparseApprox y (hΔ_card.trans (by omega)))
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
  linarith

/-- Sharp one-step hidden-representation contraction for i-SpaSP (Appendix B.2 of
`arXiv:2112.04905v1`): if $s \ge 1$, $W^{(1)}$ satisfies RIP of order $4s$ with constant
$\delta \le 0.1$, and $H = Z + E$ with $s$-row-sparse $Z$, then for any candidate active set
$\mathcal{S}$, $\mathcal{S}' = \mathrm{iSpaSPStep}(s, W^{(1)}, H, \mathcal{S})$ satisfies
$$\|\mu(H - H_{\mathcal{S}', :})\|_2 \le \frac{2}{9}\|\mu(H - H_{\mathcal{S}, :})\|_2 +
  \left(\frac{8}{3} + \sqrt{2}\right)\|\mu(E)\|_2 +
  \frac{11\sqrt{2}}{9\sqrt{s}}\|\mu(E)\|_1.$$ -/
theorem iSpaSP_one_step_hidden_res_bound {s : ℕ} {δ : ℝ}
    {W1 : Matrix d_out d_hid ℝ} {H Z E : Matrix d_hid B ℝ}
    (hs : 0 < s) (hW : W1.IsRestrictedIsometry (4 * s) δ) (hδ : δ ≤ 1 / 10)
    (hZ : IsRowSparse s Z) (hH : H = Z + E) (S : Finset d_hid) :
    let S' := iSpaSPStep s W1 H S
    vecL2Norm (matrixColSum (H - rowMask S' H)) ≤
      (2 / 9 : ℝ) * vecL2Norm (matrixColSum (H - rowMask S H)) +
        ((8 / 3 + Real.sqrt 2) * vecL2Norm (matrixColSum E) +
          (11 * Real.sqrt 2 / 9) * (vecL1Norm (matrixColSum E) / Real.sqrt s)) := by
  dsimp only
  set R : Matrix d_hid B ℝ := Z - rowMask S Z
  set Ehat : Matrix d_hid B ℝ := E - rowMask S E
  set y : d_hid → ℝ := matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H S))
  set Ω : Finset d_hid := sparseSupport (bestSparseApprox (2 * s) y)
  set ΩStar : Finset d_hid := Ω ∪ S
  set b : d_hid → ℝ := vecRestrict ΩStar (matrixColSum H)
  set b_s : d_hid → ℝ := bestSparseApprox s b
  set S' : Finset d_hid := iSpaSPStep s W1 H S
  have hS'_def : S' = sparseSupport b_s := iSpaSPStep_def s W1 H S
  have hy_eq : y = W1ᵀ *ᵥ (W1 *ᵥ matrixColSum R) + W1ᵀ *ᵥ (W1 *ᵥ matrixColSum Ehat) :=
    y_eq_gram_add W1 H Z E hH S
  have hR_compl : vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) ≤
      (2 * δ * vecL2Norm (matrixColSum R) +
        2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s))) / (1 - δ) := by
    have h := vecL2Norm_vecRestrict_compl_R_le (W1 := W1) (R := R) (Ehat := Ehat)
      hs hW hδ (hZ.sub_rowMask S)
    dsimp only at h
    rwa [← hy_eq] at h
  have hΩStar_compl : vecL2Norm (vecRestrict ΩStarᶜ (matrixColSum H)) ≤
      vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) +
        vecL2Norm (vecRestrict ΩStarᶜ (matrixColSum E)) := by
    have hsub : ΩStarᶜ ⊆ Ωᶜ := Finset.compl_subset_compl.mpr Finset.subset_union_left
    have h1 : vecL2Norm (vecRestrict ΩStarᶜ (matrixColSum R)) ≤
        vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) :=
      vecL2Norm_vecRestrict_mono hsub (matrixColSum R)
    have hRZ : vecRestrict ΩStarᶜ (matrixColSum R) = vecRestrict ΩStarᶜ (matrixColSum Z) := by
      ext i
      simp only [R, matrixColSum_sub, matrixColSum_rowMask, Pi.sub_apply, vecRestrict_apply,
        Finset.mem_compl, ΩStar, Finset.mem_union]
      by_cases hiΩ : i ∈ Ω <;> by_cases hiS : i ∈ S <;> simp [hiΩ, hiS]
    have hHE : vecRestrict ΩStarᶜ (matrixColSum H) =
        vecRestrict ΩStarᶜ (matrixColSum Z) + vecRestrict ΩStarᶜ (matrixColSum E) := by
      rw [hH, matrixColSum_add, vecRestrict_add]
    rw [hHE, ← hRZ]
    exact (vecL2Norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have hS'_sub_ΩStar : S' ⊆ ΩStar := by
    intro i hi
    rw [hS'_def] at hi
    have hne : b_s i ≠ 0 := mem_sparseSupport_iff.mp hi
    dsimp only [b_s] at hne
    rw [← vecRestrict_sparseSupport_bestSparseApprox s b, vecRestrict_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hi).elim] at hne
    dsimp only [b] at hne
    rw [vecRestrict_apply] at hne
    by_cases hiΩ : i ∈ ΩStar
    · exact hiΩ
    · rw [ite_eq_right_iff.mpr fun h ↦ (hiΩ h).elim] at hne
      exact (hne rfl).elim
  have hS'_eq_bs : vecRestrict S' (matrixColSum H) = b_s := by
    have h1 : vecRestrict S' b = b_s := by
      rw [hS'_def]
      exact vecRestrict_sparseSupport_bestSparseApprox s b
    have h2 : vecRestrict S' b = vecRestrict S' (matrixColSum H) := by
      dsimp only [b]
      rw [vecRestrict_vecRestrict, Finset.inter_eq_left.mpr hS'_sub_ΩStar]
    exact h2.symm.trans h1
  have hbs_le : vecL2Norm (b - b_s) ≤ vecL2Norm (vecRestrict ΩStar (matrixColSum E)) := by
    have hw_sp : IsSparseVec s (vecRestrict ΩStar (matrixColSum Z)) := by
      obtain ⟨T, hT_card, hT_supp⟩ := hZ.isSparseVec_matrixColSum
      refine ⟨T ∩ ΩStar, (Finset.card_le_card Finset.inter_subset_left).trans hT_card, ?_⟩
      intro j hj
      simp only [Finset.mem_inter, not_and_or] at hj
      rcases hj with hjT | hjΩ
      · simp only [vecRestrict_apply]
        split_ifs
        · exact hT_supp j hjT
        · rfl
      · simp [vecRestrict_apply, hjΩ]
    have hdiff : b - vecRestrict ΩStar (matrixColSum Z) =
        vecRestrict ΩStar (matrixColSum E) := by
      dsimp only [b]
      rw [hH, matrixColSum_add, vecRestrict_add]
      ext j
      simp
    rw [← hdiff]
    exact vecL2Norm_sub_bestSparseApprox_le_sparse b hw_sp
  have hstep1 : vecL2Norm (matrixColSum (H - rowMask S' H)) ≤
      vecL2Norm (vecRestrict Ωᶜ (matrixColSum R)) +
        Real.sqrt 2 * vecL2Norm (matrixColSum E) := by
    have hdecomp : matrixColSum (H - rowMask S' H) =
        vecRestrict ΩStarᶜ (matrixColSum H) + (b - b_s) := by
      rw [matrixColSum_sub, matrixColSum_rowMask, hS'_eq_bs]
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, b, vecRestrict_apply, Finset.mem_compl]
      by_cases hj : j ∈ ΩStar <;> simp [hj, sub_eq_add_neg]
    rw [hdecomp]
    have htri := vecL2Norm_add_le (vecRestrict ΩStarᶜ (matrixColSum H)) (b - b_s)
    have hE_pair := vecL2Norm_vecRestrict_compl_add_le ΩStar (matrixColSum E)
    linarith
  have hR_le : vecL2Norm (matrixColSum R) ≤
      vecL2Norm (matrixColSum (H - rowMask S H)) + vecL2Norm (matrixColSum Ehat) := by
    have hRE : matrixColSum R = matrixColSum (H - rowMask S H) - matrixColSum Ehat := by
      have : R = (H - rowMask S H) - Ehat := by
        dsimp only [R, Ehat]
        rw [hH, rowMask_add]
        abel
      rw [this, matrixColSum_sub]
    rw [hRE]
    exact vecL2Norm_sub_le _ _
  have hEhat_l2 : vecL2Norm (matrixColSum Ehat) ≤ vecL2Norm (matrixColSum E) := by
    rw [matrixColSum_sub_rowMask_eq_compl]
    exact vecL2Norm_vecRestrict_le _ _
  have hEhat_l1 : vecL1Norm (matrixColSum Ehat) ≤ vecL1Norm (matrixColSum E) := by
    rw [matrixColSum_sub_rowMask_eq_compl]
    exact vecL1Norm_vecRestrict_compl_le _ _
  have hδ0 : 0 ≤ δ := hW.delta_nonneg
  have h1mδ_pos : (0 : ℝ) < 1 - δ := by linarith
  have hnum_le : 2 * δ * vecL2Norm (matrixColSum R) +
      2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
        vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) ≤
      (2 / 10 : ℝ) * (vecL2Norm (matrixColSum (H - rowMask S H)) +
          vecL2Norm (matrixColSum E)) +
        (22 / 10 : ℝ) * (vecL2Norm (matrixColSum E) +
          vecL1Norm (matrixColSum E) / Real.sqrt (2 * s)) := by
    have h1 : 2 * δ * vecL2Norm (matrixColSum R) ≤
        (2 / 10 : ℝ) * (vecL2Norm (matrixColSum (H - rowMask S H)) +
          vecL2Norm (matrixColSum E)) := by
      calc 2 * δ * vecL2Norm (matrixColSum R)
        _ ≤ (2 / 10 : ℝ) * vecL2Norm (matrixColSum R) :=
            mul_le_mul_of_nonneg_right (by linarith) (vecL2Norm_nonneg _)
        _ ≤ (2 / 10 : ℝ) * (vecL2Norm (matrixColSum (H - rowMask S H)) +
              vecL2Norm (matrixColSum E)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have h2 : 2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) ≤
        (22 / 10 : ℝ) * (vecL2Norm (matrixColSum E) +
          vecL1Norm (matrixColSum E) / Real.sqrt (2 * s)) := by
      have hinner : vecL2Norm (matrixColSum Ehat) +
            vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s) ≤
          vecL2Norm (matrixColSum E) +
            vecL1Norm (matrixColSum E) / Real.sqrt (2 * s) :=
        add_le_add hEhat_l2 (div_le_div_of_nonneg_right hEhat_l1 (Real.sqrt_nonneg _))
      have hnonneg : 0 ≤ vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s) :=
        add_nonneg (vecL2Norm_nonneg _)
          (div_nonneg (vecL1Norm_nonneg _) (Real.sqrt_nonneg _))
      calc 2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
            vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s))
        _ ≤ (22 / 10 : ℝ) * (vecL2Norm (matrixColSum Ehat) +
              vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnonneg
        _ ≤ (22 / 10 : ℝ) * (vecL2Norm (matrixColSum E) +
              vecL1Norm (matrixColSum E) / Real.sqrt (2 * s)) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
    linarith
  have hdiv_le : (2 * δ * vecL2Norm (matrixColSum R) +
      2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
        vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s))) / (1 - δ) ≤
      ((2 / 10 : ℝ) * (vecL2Norm (matrixColSum (H - rowMask S H)) +
          vecL2Norm (matrixColSum E)) +
        (22 / 10 : ℝ) * (vecL2Norm (matrixColSum E) +
          vecL1Norm (matrixColSum E) / Real.sqrt (2 * s))) / (9 / 10 : ℝ) := by
    have hnum_nonneg : 0 ≤ 2 * δ * vecL2Norm (matrixColSum R) +
        2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) := by
      have h1 : 0 ≤ 2 * δ * vecL2Norm (matrixColSum R) :=
        mul_nonneg (mul_nonneg zero_le_two hδ0) (vecL2Norm_nonneg _)
      have h2 : 0 ≤ 2 * (1 + δ) * (vecL2Norm (matrixColSum Ehat) +
          vecL1Norm (matrixColSum Ehat) / Real.sqrt (2 * s)) :=
        mul_nonneg (by linarith)
          (add_nonneg (vecL2Norm_nonneg _) (div_nonneg (vecL1Norm_nonneg _) (Real.sqrt_nonneg _)))
      linarith
    exact div_le_div₀ (by linarith) hnum_le (by norm_num) (by linarith)
  have hsqrt2s : vecL1Norm (matrixColSum E) / Real.sqrt (2 * s) =
      (Real.sqrt 2 / 2) * (vecL1Norm (matrixColSum E) / Real.sqrt s) := by
    have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [Real.sqrt_mul zero_le_two (s : ℝ)]
    field_simp [hs_pos.ne', hsq2_pos.ne']
    nlinarith [Real.sq_sqrt zero_le_two, vecL1Norm_nonneg (matrixColSum E)]
  have halg : ((2 / 10 : ℝ) * (vecL2Norm (matrixColSum (H - rowMask S H)) +
        vecL2Norm (matrixColSum E)) +
      (22 / 10 : ℝ) * (vecL2Norm (matrixColSum E) +
        vecL1Norm (matrixColSum E) / Real.sqrt (2 * s))) / (9 / 10 : ℝ) +
      Real.sqrt 2 * vecL2Norm (matrixColSum E) =
      (2 / 9 : ℝ) * vecL2Norm (matrixColSum (H - rowMask S H)) +
        ((8 / 3 + Real.sqrt 2) * vecL2Norm (matrixColSum E) +
          (11 * Real.sqrt 2 / 9) * (vecL1Norm (matrixColSum E) / Real.sqrt s)) := by
    rw [hsqrt2s]
    ring
  linarith

/-- Unrolled $t$-iteration sharp hidden-representation error bound for i-SpaSP under RIP of
order $4s$ with $\delta \le 0.1$. -/
theorem iSpaSP_hidden_res_bound_sharp (t : ℕ) {s : ℕ} {δ : ℝ}
    {W1 : Matrix d_out d_hid ℝ} {H Z E : Matrix d_hid B ℝ}
    (hs : 0 < s) (hW : W1.IsRestrictedIsometry (4 * s) δ) (hδ : δ ≤ 1 / 10)
    (hZ : IsRowSparse s Z) (hH : H = Z + E) :
    vecL2Norm (matrixColSum (H - rowMask (iSpaSPActiveSet t s W1 H) H)) ≤
      (2 / 9 : ℝ) ^ t * vecL2Norm (matrixColSum H) +
        (24 / 7 + 9 * Real.sqrt 2 / 7) * vecL2Norm (matrixColSum E) +
        (11 * Real.sqrt 2 / 7) * (vecL1Norm (matrixColSum E) / Real.sqrt s) := by
  set C : ℝ := (8 / 3 + Real.sqrt 2) * vecL2Norm (matrixColSum E) +
    (11 * Real.sqrt 2 / 9) * (vecL1Norm (matrixColSum E) / Real.sqrt s)
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ (8 / 3 + Real.sqrt 2) * vecL2Norm (matrixColSum E) :=
      mul_nonneg (by positivity) (vecL2Norm_nonneg _)
    have h2 : 0 ≤ (11 * Real.sqrt 2 / 9) * (vecL1Norm (matrixColSum E) / Real.sqrt s) :=
      mul_nonneg (by positivity) (div_nonneg (vecL1Norm_nonneg _) (Real.sqrt_nonneg _))
    dsimp only [C]
    linarith
  have hind : ∀ k : ℕ,
      vecL2Norm (matrixColSum (H - rowMask (iSpaSPActiveSet k s W1 H) H)) ≤
        (2 / 9 : ℝ) ^ k * vecL2Norm (matrixColSum H) + (9 / 7 : ℝ) * C := by
    intro k
    induction k with
    | zero =>
        simp only [iSpaSPActiveSet_zero, rowMask_empty, sub_zero, pow_zero, one_mul]
        linarith
    | succ k ih =>
        rw [iSpaSPActiveSet_succ]
        have hstep := iSpaSP_one_step_hidden_res_bound hs hW hδ hZ hH
          (iSpaSPActiveSet k s W1 H)
        dsimp only at hstep
        calc vecL2Norm (matrixColSum (H - rowMask (iSpaSPStep s W1 H
              (iSpaSPActiveSet k s W1 H)) H))
          _ ≤ (2 / 9 : ℝ) * vecL2Norm (matrixColSum
                (H - rowMask (iSpaSPActiveSet k s W1 H) H)) + C := hstep
          _ ≤ (2 / 9 : ℝ) * ((2 / 9 : ℝ) ^ k * vecL2Norm (matrixColSum H) +
                (9 / 7 : ℝ) * C) + C := by linarith
          _ = (2 / 9 : ℝ) ^ (k + 1) * vecL2Norm (matrixColSum H) + (9 / 7 : ℝ) * C := by
              rw [pow_succ']
              ring
  have hfinal := hind t
  have h97 : (9 / 7 : ℝ) * C =
      (24 / 7 + 9 * Real.sqrt 2 / 7) * vecL2Norm (matrixColSum E) +
        (11 * Real.sqrt 2 / 7) * (vecL1Norm (matrixColSum E) / Real.sqrt s) := by
    dsimp only [C]
    ring
  linarith

/-- **Lemma 1**: Under Assumption `\ref{assm:rip}`
(`SatisfiesRIPAssumption s W1`) with $s \ge 1$ and $H = Z + E$ where $Z$ is $s$-row-sparse,
after $t$ iterations of i-SpaSP:
1. the pruned hidden representation $H_{\mathcal{S}_t, :}$ is $s$-row-sparse, and
2. $\|\mu(H - H_{\mathcal{S}_t, :})\|_2 \le (0.444)^t \|\mu(H)\|_2 +
   \left(14 + \frac{7}{\sqrt{s}}\right)\|\mu(E)\|_1$. -/
theorem iSpaSP_hidden_res_bound (t : ℕ) {s : ℕ}
    {W1 : Matrix d_out d_hid ℝ} {H Z E : Matrix d_hid B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hZ : IsRowSparse s Z) (hH : H = Z + E) :
    IsRowSparse s (rowMask (iSpaSPActiveSet t s W1 H) H) ∧
      vecL2Norm (matrixColSum (H - rowMask (iSpaSPActiveSet t s W1 H) H)) ≤
        (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum H) +
          (14 + 7 / Real.sqrt s) * vecL1Norm (matrixColSum E) := by
  refine ⟨isRowSparse_rowMask (card_iSpaSPActiveSet_le t s W1 H) H, ?_⟩
  rcases satisfiesRIPAssumption_iff.mp hRIP with ⟨δ, hδ, hW⟩
  have hsharp := iSpaSP_hidden_res_bound_sharp t (by omega : 0 < s) hW hδ hZ hH
  have hpow : (2 / 9 : ℝ) ^ t * vecL2Norm (matrixColSum H) ≤
      (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum H) :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) t) (vecL2Norm_nonneg _)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hl2_le_l1 : vecL2Norm (matrixColSum E) ≤ vecL1Norm (matrixColSum E) :=
    vecL2Norm_le_vecL1Norm _
  have hc1 : (24 / 7 + 9 * Real.sqrt 2 / 7) * vecL2Norm (matrixColSum E) ≤
      14 * vecL1Norm (matrixColSum E) := by
    have hcoeff : 24 / 7 + 9 * Real.sqrt 2 / 7 ≤ 14 := by linarith
    calc (24 / 7 + 9 * Real.sqrt 2 / 7) * vecL2Norm (matrixColSum E)
      _ ≤ 14 * vecL2Norm (matrixColSum E) :=
          mul_le_mul_of_nonneg_right hcoeff (vecL2Norm_nonneg _)
      _ ≤ 14 * vecL1Norm (matrixColSum E) :=
          mul_le_mul_of_nonneg_left hl2_le_l1 (by norm_num)
  have hc2 : (11 * Real.sqrt 2 / 7) * (vecL1Norm (matrixColSum E) / Real.sqrt s) ≤
      (7 / Real.sqrt s) * vecL1Norm (matrixColSum E) := by
    have hcoeff : 11 * Real.sqrt 2 / 7 ≤ 7 := by linarith
    have hnonneg : 0 ≤ vecL1Norm (matrixColSum E) / Real.sqrt s :=
      div_nonneg (vecL1Norm_nonneg _) (Real.sqrt_nonneg _)
    calc (11 * Real.sqrt 2 / 7) * (vecL1Norm (matrixColSum E) / Real.sqrt s)
      _ ≤ 7 * (vecL1Norm (matrixColSum E) / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = (7 / Real.sqrt s) * vecL1Norm (matrixColSum E) := by ring
  linarith

end HiddenResidualConvergence

/-! ### 3. Frobenius output residual bound: Theorem 2 -/

section FrobeniusOutputResidual

variable {d_in d_hid d_out B : Type*}

private lemma frobenius_norm_sq [Fintype d_out] [Fintype B] (A : Matrix d_out B ℝ) :
    ‖A‖ ^ 2 = ∑ i : d_out, ∑ j : B, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hsum_nonneg : 0 ≤ ∑ i : d_out, ∑ j : B, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nonneg]
  norm_num

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      nlinarith

/-- Frobenius-to-column-sum matrix multiplication inequality (Appendix B.3 of
`arXiv:2112.04905v1`): if $M \in \mathbb{R}^{d_{\mathrm{hid}} \times B}$ is entrywise
nonnegative ($M_{z, j} \ge 0$), then $\|W^{(1)} M\|_F \le \|W^{(1)}\|_F \|\mu(M)\|_2$. -/
theorem frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum
    [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) {M : Matrix d_hid B ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ‖W1 * M‖ ≤ ‖W1‖ * vecL2Norm (matrixColSum M) := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (vecL2Norm_nonneg _))).mp ?_
  rw [mul_pow, sq_vecL2Norm, frobenius_norm_sq, frobenius_norm_sq]
  have hentry : ∀ (i : d_out) (j : B),
      ((W1 * M) i j) ^ 2 ≤ (∑ z : d_hid, W1 i z ^ 2) * (∑ z : d_hid, M z j ^ 2) := by
    intro i j
    have hcs := abs_dotProduct_le_vecL2Norm_mul (fun z ↦ W1 i z) (fun z ↦ M z j)
    have hcs_sq : (dotProduct (fun z ↦ W1 i z) (fun z ↦ M z j)) ^ 2 ≤
        (vecL2Norm (fun z ↦ W1 i z) * vecL2Norm (fun z ↦ M z j)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_def, vecL2NormSq_def] at hcs_sq
    simpa only [Matrix.mul_apply, dotProduct] using hcs_sq
  have hsum_ij : (∑ i : d_out, ∑ j : B, ((W1 * M) i j) ^ 2) ≤
      (∑ i : d_out, ∑ z : d_hid, W1 i z ^ 2) * (∑ z : d_hid, ∑ j : B, M z j ^ 2) := by
    calc ∑ i : d_out, ∑ j : B, ((W1 * M) i j) ^ 2
      _ ≤ ∑ i : d_out, ∑ j : B,
            (∑ z : d_hid, W1 i z ^ 2) * (∑ z : d_hid, M z j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ∑ i : d_out, (∑ z : d_hid, W1 i z ^ 2) * (∑ j : B, ∑ z : d_hid, M z j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : d_out, ∑ z : d_hid, W1 i z ^ 2) * (∑ j : B, ∑ z : d_hid, M z j ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ i : d_out, ∑ z : d_hid, W1 i z ^ 2) * (∑ z : d_hid, ∑ j : B, M z j ^ 2) :=
          congrArg ((∑ i : d_out, ∑ z : d_hid, W1 i z ^ 2) * ·) Finset.sum_comm
  have hcol_sq : (∑ z : d_hid, ∑ j : B, M z j ^ 2) ≤ vecL2NormSq (matrixColSum M) := by
    rw [vecL2NormSq_def]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [matrixColSum_apply]
    exact sum_sq_le_sq_sum Finset.univ (fun j ↦ M z j) (fun j _ ↦ hM z j)
  have hW1_nonneg : 0 ≤ ∑ i : d_out, ∑ z : d_hid, W1 i z ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z _ ↦ sq_nonneg _
  exact hsum_ij.trans (mul_le_mul_of_nonneg_left hcol_sq hW1_nonneg)

/-- Output residual Frobenius bound for any entrywise-nonnegative hidden
representation matrix $H$. -/
theorem iSpaSP_vfrob_bound_of_nonneg (t : ℕ) {s : ℕ}
    [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W1 : Matrix d_out d_hid ℝ} {H Z E : Matrix d_hid B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hZ : IsRowSparse s Z) (hH : H = Z + E) (hH_nonneg : ∀ i j, 0 ≤ H i j) :
    ‖iSpaSPResidual t s W1 H‖ ≤
      ‖W1‖ * ((0.444 : ℝ) ^ t * vecL2Norm (matrixColSum H) +
        (14 + 7 / Real.sqrt s) * vecL1Norm (matrixColSum E)) := by
  rw [iSpaSPResidual_eq_mul_sub_rowMask]
  have hdiff_nonneg : ∀ i j, 0 ≤ (H - rowMask (iSpaSPActiveSet t s W1 H) H) i j := by
    intro i j
    simp only [Matrix.sub_apply, rowMask_apply]
    by_cases hi : i ∈ iSpaSPActiveSet t s W1 H
    · simp [hi]
    · simp [hi, hH_nonneg i j]
  have hmul := frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum W1 hdiff_nonneg
  have hhid := (iSpaSP_hidden_res_bound t hs hRIP hZ hH).2
  exact hmul.trans (mul_le_mul_of_nonneg_left hhid (norm_nonneg W1))

/-- **Theorem 2**: For a two-layer ReLU feed-forward network with hidden
representation $H = \sigma(W^{(0)} X) = Z + E$ ($Z$ $s$-row-sparse, $s \ge 1$) and $W^{(1)}$
satisfying Assumption `\ref{assm:rip}`, the Frobenius norm of the output residual
$V_t = W^{(1)} H - W^{(1)}_{:, \mathcal{S}_t} H_{\mathcal{S}_t, :}$ after $t$ iterations of
i-SpaSP satisfies
$$\|V_t\|_F \le \|W^{(1)}\|_F \cdot \left((0.444)^t \|\mu(H)\|_2 +
  \left(14 + \frac{7}{\sqrt{s}}\right)\|\mu(E)\|_1\right).$$ -/
theorem iSpaSP_vfrob_bound (t : ℕ) {s : ℕ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ}
    {X : Matrix d_in B ℝ} {Z E : Matrix d_hid B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hZ : IsRowSparse s Z) (hH : twoLayerHidden W0 X = Z + E) :
    ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
      ‖W1‖ * ((0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) +
        (14 + 7 / Real.sqrt s) * vecL1Norm (matrixColSum E)) :=
  iSpaSP_vfrob_bound_of_nonneg t hs hRIP hZ hH (twoLayerHidden_nonneg W0 X)

end FrobeniusOutputResidual

end Papers.arxiv_2112_04905
