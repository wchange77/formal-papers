module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Belabbas, A. Olshevsky,
   "Interpretable Gradient Descent for Kalman Gain", arXiv:2507.14354,
   https://arxiv.org/abs/2507.14354. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14354.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Form Dominance and Coercivity of the Innovations Loss

Formalization of the quadratic form dominance lemma, the expanded coercivity lemma for the
one-step predictor loss $J_{\mathrm{pred}}(L)$, and the coercivity and sublevel-set compactness
theorems for the innovations loss $J_{\mathrm{innov}}(L)$.

## Main declarations

* Quadratic form dominance:
  `not_forall_ratio_quadratic_without_posSemidef` (counterexample without positive
  semidefiniteness) and `exists_quadratic_le_mul_of_posSemidef` (sharp positive-semidefinite
  repair).
* Predictor loss lower bounds (`\eqref{eq:jlowerbound}`):
  `predLoss_ge_minEig_mul_trace_predObsGramian` and `predLoss_ge_minEig_Rv_mul_sum_norm_sq`.
* Coercivity and compactness:
  `tendsto_predLoss_atTop_of_isObservable`, `tendsto_innovLoss_atTop_of_isObservable_mul`, and
  `isCompact_sublevelSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14354`): Section 4 and Section 5
(`\label{sec:coercivity_issue}`, `\eqref{eq:jlowerbound}`--
`\eqref{eq:p}`).

## Formalization Notes

See `README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`, which omits
positive semidefiniteness of $M$ and $N$ in the paper statement;
`not_forall_ratio_quadratic_without_posSemidef` provides a $2 \times 2$ counterexample and
`exists_quadratic_le_mul_of_posSemidef` proves the repaired inequality.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal

namespace Papers.arxiv_2507_14354

section QuadraticRatio

/-- Counterexample showing that `\label{lemma:ratio_quadratic}` fails for general real symmetric
matrices without positive semidefiniteness: $M = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ and $N = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0
\end{smallmatrix}\bigr)$ satisfy $x^\top N x = 0 \implies x^\top M x = 0$, yet no finite $\beta$
satisfies $x^\top M x \le \beta x^\top N x$ for all $x \in \mathbb{R}^2$. -/
theorem not_forall_ratio_quadratic_without_posSemidef :
    ∃ (M N : Matrix (Fin 2) (Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧
      (∀ x : Fin 2 → ℝ, x ⬝ᵥ N *ᵥ x = 0 → x ⬝ᵥ M *ᵥ x = 0) ∧
      ¬ ∃ β : ℝ, ∀ x : Fin 2 → ℝ, x ⬝ᵥ M *ᵥ x ≤ β * (x ⬝ᵥ N *ᵥ x) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨M, N, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  · intro x hx
    have hNx : x ⬝ᵥ N *ᵥ x = (x 0) ^ 2 := by
      simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq]
    have hMx : x ⬝ᵥ M *ᵥ x = 2 * x 0 * x 1 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hNx, sq_eq_zero_iff] at hx; simp [hMx, hx]
  · rintro ⟨β, hβ⟩
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else (|β| + 1) / 2
    have hNx : x ⬝ᵥ N *ᵥ x = 1 := by
      simp [N, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hMx : x ⬝ᵥ M *ᵥ x = |β| + 1 := by
      simp [M, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hle := hβ x
    rw [hNx, hMx, mul_one] at hle; linarith [le_abs_self β]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {v : n → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v = 0) : M *ᵥ v = 0 := by
  classical
  have hMh : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM.1
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hinner0 : ⟪u, M.toEuclideanLin u⟫_ℝ = 0 := by
    simpa [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hv
  have hMu_sum : M.toEuclideanLin u =
      ∑ j : n, (hMh.eigenvalues j * ⟪hMh.eigenvectorBasis j, u⟫_ℝ) • hMh.eigenvectorBasis j := by
    conv_lhs => rw [← hMh.eigenvectorBasis.sum_repr u]
    simp_rw [map_sum, map_smul, hMh.toEuclideanLin_eigenvectorBasis,
      OrthonormalBasis.repr_apply_apply, smul_smul, RCLike.ofReal_real_eq_id, id_eq, mul_comm]
  have heig_nonneg : ∀ j : n, 0 ≤ hMh.eigenvalues j := fun j ↦ by
    rw [hMh.eigenvalues_eq j]; simpa using hM.dotProduct_mulVec_nonneg (hMh.eigenvectorBasis j)
  have hinner_eq : ⟪u, M.toEuclideanLin u⟫_ℝ =
      ∑ j : n, hMh.eigenvalues j * ⟪hMh.eigenvectorBasis j, u⟫_ℝ ^ 2 := by
    conv_lhs => rw [← hMh.eigenvectorBasis.sum_repr u]
    rw [hMh.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [hinner_eq] at hinner0
  have hterm0 : ∀ j ∈ Finset.univ, hMh.eigenvalues j * ⟪hMh.eigenvectorBasis j, u⟫_ℝ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (heig_nonneg j) (sq_nonneg _)).mp
      hinner0
  have hlin0 : M.toEuclideanLin u = 0 := by
    rw [hMu_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcoeff : hMh.eigenvalues j * ⟪hMh.eigenvectorBasis j, u⟫_ℝ = 0 := by
      rcases mul_eq_zero.mp (hterm0 j (Finset.mem_univ j)) with h0 | h0
      · rw [h0, zero_mul]
      · rw [sq_eq_zero_iff.mp h0, mul_zero]
    rw [hcoeff, zero_smul]
  exact congrArg WithLp.ofLp hlin0

/-- Sharp positive-semidefinite version of `\label{lemma:ratio_quadratic}`: if $M, N \succeq 0$
are real symmetric positive semidefinite matrices such that $x^\top N x = 0 \implies x^\top M x = 0$
for all $x \in \mathbb{R}^n$, then there exists $\beta \ge 0$ such that
$x^\top M x \le \beta x^\top N x$ for all $x \in \mathbb{R}^n$. -/
theorem exists_quadratic_le_mul_of_posSemidef {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hker : ∀ x : n → ℝ, x ⬝ᵥ N *ᵥ x = 0 → x ⬝ᵥ M *ᵥ x = 0) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ x : n → ℝ, x ⬝ᵥ M *ᵥ x ≤ β * (x ⬝ᵥ N *ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty n with hemp | hne
  · exact ⟨0, le_rfl, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hMh : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM.1
    have hNh : N.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hN.1
    let b := hNh.eigenvectorBasis
    let ev := hNh.eigenvalues
    have hev_nonneg : ∀ i : n, 0 ≤ ev i := fun i ↦ by
      dsimp only [ev]; rw [hNh.eigenvalues_eq i]
      simpa using hN.dotProduct_mulVec_nonneg (hNh.eigenvectorBasis i)
    have hnull : ∀ i : n, ev i = 0 → M.toEuclideanLin (b i) = 0 := by
      intro i hi; dsimp only [ev, b] at hi ⊢
      have hNi : (hNh.eigenvectorBasis i : n → ℝ) ⬝ᵥ N *ᵥ ⇑(hNh.eigenvectorBasis i) = 0 := by
        have heq := hNh.eigenvalues_eq i; rw [hi] at heq; simpa using heq.symm
      ext j; exact congr_fun (posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hM (hker _ hNi)) j
    let S : Finset n := Finset.univ.filter fun i ↦ 0 < ev i
    let μ : ℝ := if hS : S.Nonempty then S.inf' hS ev else 1
    have hμ_pos : 0 < μ := by
      dsimp only [μ]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      · exact zero_lt_one
    have hμ_le : ∀ i ∈ S, μ ≤ ev i := fun i hi ↦ by
      dsimp only [μ]; rw [dite_eq_left ⟨i, hi⟩]; exact Finset.inf'_le ev hi
    have hmax_nonneg : 0 ≤ hMh.maxEigenvalue :=
      (hMh.posSemidef_iff_minEigenvalue_nonneg.mp hM).trans hMh.minEigenvalue_le_maxEigenvalue
    refine ⟨hMh.maxEigenvalue * μ⁻¹, mul_nonneg hmax_nonneg (inv_nonneg.mpr hμ_pos.le), fun x ↦ ?_⟩
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
    let uPos : EuclideanSpace ℝ n := ∑ i ∈ S, b.repr u i • b i
    let uZero : EuclideanSpace ℝ n := ∑ i ∈ Finset.univ \ S, b.repr u i • b i
    have hu_split : u = uPos + uZero := by
      have hsum := Finset.sum_sdiff (f := fun i ↦ b.repr u i • b i) (Finset.subset_univ S)
      rw [add_comm] at hsum; exact (b.sum_repr u).symm.trans hsum.symm
    have hMuZero : M.toEuclideanLin uZero = 0 := by
      dsimp only [uZero]; rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_not : ¬ (0 < ev i) := fun hpos ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      rw [map_smul, hnull i (le_antisymm (not_lt.mp hi_not) (hev_nonneg i)), smul_zero]
    have hquadM : x ⬝ᵥ M *ᵥ x = ⟪uPos, M.toEuclideanLin uPos⟫_ℝ := by
      have h1 : x ⬝ᵥ M *ᵥ x = ⟪u, M.toEuclideanLin u⟫_ℝ := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [h1, hu_split, map_add, hMuZero, add_zero, inner_add_left]
      have horth : ⟪uZero, M.toEuclideanLin uPos⟫_ℝ = 0 := by
        have hsym : ⟪uZero, M.toEuclideanLin uPos⟫_ℝ = ⟪M.toEuclideanLin uZero, uPos⟫_ℝ := by
          have hL : (M.toEuclideanLin uPos).ofLp = M *ᵥ uPos.ofLp := rfl
          have hR : (M.toEuclideanLin uZero).ofLp = M *ᵥ uZero.ofLp := rfl
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, hL, hR]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          conv_lhs => rw [← (Matrix.isHermitian_iff_isSymm.mp hM.1).eq]
        rw [hsym, hMuZero, inner_zero_left]
      rw [horth, add_zero]
    have huPos_norm : ‖uPos‖ ^ 2 = ∑ i ∈ S, (b.repr u i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [uPos]
      let c : n → ℝ := fun i ↦ if i ∈ S then b.repr u i else 0
      have hsum_c : ∑ i ∈ S, c i • b i = ∑ i ∈ (Finset.univ : Finset n), c i • b i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [c, hiS]
      have hc : ∑ i ∈ S, b.repr u i • b i = ∑ i : n, c i • b i :=
        (Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]).trans hsum_c
      rw [hc, b.orthonormal.inner_sum]
      have hsum_c2 : ∑ i ∈ S, (starRingEnd ℝ) (c i) * c i =
          ∑ i ∈ (Finset.univ : Finset n), (starRingEnd ℝ) (c i) * c i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [c, hiS]
      rw [← hsum_c2]; exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi, sq]
    have hquadN : ∑ i ∈ S, ev i * (b.repr u i) ^ 2 ≤ x ⬝ᵥ N *ᵥ x := by
      have h1 : x ⬝ᵥ N *ᵥ x = ⟪u, N.toEuclideanLin u⟫_ℝ := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hquad_eq : ⟪u, N.toEuclideanLin u⟫_ℝ = ∑ i : n, ev i * (b.repr u i) ^ 2 := by
        conv_lhs => rw [← b.sum_repr u]
        rw [hNh.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, Real.norm_eq_abs, sq_abs]
      rw [h1, hquad_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
        mul_nonneg (hev_nonneg i) (sq_nonneg _)
    have hsum_le : μ * ‖uPos‖ ^ 2 ≤ x ⬝ᵥ N *ᵥ x := by
      rw [huPos_norm, Finset.mul_sum]
      exact (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (hμ_le i hi) (sq_nonneg _)).trans hquadN
    have hnorm_le : ‖uPos‖ ^ 2 ≤ μ⁻¹ * (x ⬝ᵥ N *ᵥ x) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hμ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul] at hmul
    rw [hquadM]
    calc ⟪uPos, M.toEuclideanLin uPos⟫_ℝ
        ≤ hMh.maxEigenvalue * ‖uPos‖ ^ 2 := by
          simpa using hMh.re_inner_le_maxEigenvalue_mul_norm_sq uPos
      _ ≤ hMh.maxEigenvalue * (μ⁻¹ * (x ⬝ᵥ N *ᵥ x)) :=
          mul_le_mul_of_nonneg_left hnorm_le hmax_nonneg
      _ = (hMh.maxEigenvalue * μ⁻¹) * (x ⬝ᵥ N *ᵥ x) := (mul_assoc _ _ _).symm

end QuadraticRatio

section PredLossLowerBounds

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

private lemma minEigenvalue_mul_trace_mul_transpose_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {S : Matrix m m ℝ} (hS : S.IsHermitian) (B : Matrix p m ℝ) :
    hS.minEigenvalue * (B * Bᵀ).trace ≤ (B * S * Bᵀ).trace := by
  have htr1 : (B * Bᵀ).trace = ∑ i : p, (fun j ↦ B i j) ⬝ᵥ (fun j ↦ B i j) := by
    simp [Matrix.trace, Matrix.mul_apply, dotProduct]
  have htr2 : (B * S * Bᵀ).trace = ∑ i : p, (fun j ↦ B i j) ⬝ᵥ S *ᵥ (fun j ↦ B i j) := by
    simp only [Matrix.trace, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
  rw [htr1, htr2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hS.minEigenvalue_mul_dotProduct_le _

omit [DecidableEq n] in
private lemma trace_mul_transpose_eq_norm_sq (B : Matrix p n ℝ) : (B * Bᵀ).trace = ‖B‖ ^ 2 := by
  rw [(real_inner_self_eq_norm_sq B).symm, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Matrix.trace, Matrix.mul_apply]

omit [DecidableEq n] in
private lemma trace_transpose_mul_eq_norm_sq (B : Matrix p n ℝ) : (Bᵀ * B).trace = ‖B‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, trace_mul_transpose_eq_norm_sq]

private lemma hasSum_predLoss_terms [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) :
    HasSum (fun k : ℕ ↦
      (C * (predClosedLoopF A C L) ^ k * (Qw + L * Rv * Lᵀ) *
        ((predClosedLoopF A C L) ^ k)ᵀ * Cᵀ).trace)
      (predLoss A C Qw Rv L - Rv.trace) := by
  have hF : (predClosedLoopF A C L).IsSchurStable :=
    mem_predStabilizingGains_iff_isSchurStable.mp hL
  have hsum := hF.transpose.hasSum_steinSeries (Qw + L * Rv * Lᵀ)
  let φ : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (C * X * Cᵀ).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul] }
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hmapped := hsum.map φ hφ
  have heq : (φ ∘ fun k : ℕ ↦
      ((predClosedLoopF A C L)ᵀ)ᵀ ^ k * (Qw + L * Rv * Lᵀ) * (predClosedLoopF A C L)ᵀ ^ k) =
      fun k : ℕ ↦ (C * (predClosedLoopF A C L) ^ k * (Qw + L * Rv * Lᵀ) *
        ((predClosedLoopF A C L) ^ k)ᵀ * Cᵀ).trace := by
    ext k; simp [φ, Matrix.transpose_pow, Matrix.mul_assoc]
  rw [heq] at hmapped
  have hval : φ (Matrix.steinSeries (predClosedLoopF A C L)ᵀ (Qw + L * Rv * Lᵀ)) =
      predLoss A C Qw Rv L - Rv.trace := by
    simp [φ, predLoss_def, predSteadyStateErrorCov_def, Matrix.trace_add]
  rwa [hval] at hmapped

private lemma hasSum_trace_predObsGramian [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {L : Matrix n p ℝ} (hL : L ∈ predStabilizingGains A C) :
    HasSum (fun k : ℕ ↦ ‖C * (predClosedLoopF A C L) ^ k‖ ^ 2) (predObsGramian A C L).trace := by
  have hF : (predClosedLoopF A C L).IsSchurStable :=
    mem_predStabilizingGains_iff_isSchurStable.mp hL
  have hsum := hF.hasSum_steinSeries (Cᵀ * C)
  let trCLM : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := Matrix.trace_smul }
  have htr : Continuous trCLM := by dsimp [trCLM]; fun_prop
  have hmapped := hsum.map trCLM htr
  have heq : (trCLM ∘ fun k : ℕ ↦
      (predClosedLoopF A C L)ᵀ ^ k * (Cᵀ * C) * (predClosedLoopF A C L) ^ k) =
      fun k : ℕ ↦ ‖C * (predClosedLoopF A C L) ^ k‖ ^ 2 := by
    ext k
    have hassoc : (predClosedLoopF A C L)ᵀ ^ k * (Cᵀ * C) * (predClosedLoopF A C L) ^ k =
        (C * (predClosedLoopF A C L) ^ k)ᵀ * (C * (predClosedLoopF A C L) ^ k) := by
      simp [Matrix.transpose_pow, Matrix.transpose_mul, Matrix.mul_assoc]
    dsimp only [Function.comp_def, trCLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hassoc, trace_transpose_mul_eq_norm_sq]
  rwa [heq, ← predObsGramian_def] at hmapped

/-- Lower bound (`\eqref{eq:jlowerbound}`) on the prediction loss $J_{\mathrm{pred}}(L)$ in
terms of $\lambda_{\min}(Q_w)$ and the trace of the predictor observability Gramian $X_o(L)$. -/
theorem predLoss_ge_minEig_mul_trace_predObsGramian [Nonempty n] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) :
    hQw.isHermitian.minEigenvalue * (predObsGramian A C L).trace ≤ predLoss A C Qw Rv L := by
  have hLR : (L * Rv * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hRv.posSemidef.mul_mul_conjTranspose_same L
  have hSL : (Qw + L * Rv * Lᵀ).PosDef := Matrix.PosDef.add_posSemidef hQw hLR
  have hle_terms : ∀ k : ℕ,
      hSL.isHermitian.minEigenvalue * ‖C * (predClosedLoopF A C L) ^ k‖ ^ 2 ≤
        (C * (predClosedLoopF A C L) ^ k * (Qw + L * Rv * Lᵀ) *
          ((predClosedLoopF A C L) ^ k)ᵀ * Cᵀ).trace := fun k ↦ by
    have h1 := minEigenvalue_mul_trace_mul_transpose_le hSL.isHermitian
      (C * (predClosedLoopF A C L) ^ k)
    rw [trace_mul_transpose_eq_norm_sq] at h1
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h1
  have hbound : hSL.isHermitian.minEigenvalue * (predObsGramian A C L).trace ≤
      predLoss A C Qw Rv L - Rv.trace := hasSum_le hle_terms
    ((hasSum_trace_predObsGramian hL).mul_left hSL.isHermitian.minEigenvalue)
    (hasSum_predLoss_terms hL)
  have heig_le : hQw.isHermitian.minEigenvalue ≤ hSL.isHermitian.minEigenvalue := by
    have hLR_nonneg : 0 ≤ hLR.isHermitian.minEigenvalue :=
      hLR.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hLR
    linarith [hQw.isHermitian.le_minEigenvalue_add hLR.isHermitian]
  have htr_gram : 0 ≤ (predObsGramian A C L).trace :=
    (hasSum_trace_predObsGramian hL).nonneg fun _ ↦ sq_nonneg _
  have htr_Rv : 0 ≤ Rv.trace := hRv.posSemidef.trace_nonneg
  nlinarith

private lemma predLoss_term_ge_minEig_Rv [DecidableEq p] [Nonempty p] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) (L : Matrix n p ℝ) (k : ℕ) :
    hRv.isHermitian.minEigenvalue * ‖C * (predClosedLoopF A C L) ^ k * L‖ ^ 2 ≤
      (C * (predClosedLoopF A C L) ^ k * (Qw + L * Rv * Lᵀ) *
        ((predClosedLoopF A C L) ^ k)ᵀ * Cᵀ).trace := by
  let Bk := C * (predClosedLoopF A C L) ^ k
  have h1 := minEigenvalue_mul_trace_mul_transpose_le hRv.isHermitian (Bk * L)
  rw [trace_mul_transpose_eq_norm_sq] at h1
  have hdiff : Bk * (Qw + L * Rv * Lᵀ) * Bkᵀ - (Bk * L) * Rv * (Bk * L)ᵀ = Bk * Qw * Bkᵀ := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hnonneg : 0 ≤ (Bk * Qw * Bkᵀ).trace := (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQw.posSemidef.mul_mul_conjTranspose_same Bk : (Bk * Qw * Bkᵀ).PosSemidef).trace_nonneg
  have htr_sub : (Bk * (Qw + L * Rv * Lᵀ) * Bkᵀ).trace - ((Bk * L) * Rv * (Bk * L)ᵀ).trace =
      (Bk * Qw * Bkᵀ).trace := by rw [← Matrix.trace_sub, hdiff]
  have h2 : ((Bk * L) * Rv * (Bk * L)ᵀ).trace ≤ (Bk * (Qw + L * Rv * Lᵀ) * Bkᵀ).trace := by
    linarith
  simpa [Bk, Matrix.mul_assoc] using h1.trans h2

private lemma summable_norm_predClosedLoopF_pow_mul [DecidableEq p] [Nonempty n] [Nonempty p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) :
    Summable (fun k : ℕ ↦ ‖C * (predClosedLoopF A C L) ^ k * L‖ ^ 2) := by
  have hμ : 0 < hRv.isHermitian.minEigenvalue := hRv.minEigenvalue_pos
  have hsum_scaled : Summable (fun k : ℕ ↦
      hRv.isHermitian.minEigenvalue * ‖C * (predClosedLoopF A C L) ^ k * L‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hμ.le (sq_nonneg _))
      (predLoss_term_ge_minEig_Rv hQw hRv L) (hasSum_predLoss_terms hL).summable
  simpa [inv_mul_cancel_left₀ hμ.ne'] using hsum_scaled.mul_left hRv.isHermitian.minEigenvalue⁻¹

/-- Lower bound (`\eqref{eq:jlowerbound}`) on the prediction loss $J_{\mathrm{pred}}(L)$ in
terms of $\lambda_{\min}(R_v) \sum_{k=0}^\infty \|C (A - L C)^k L\|_F^2$. -/
theorem predLoss_ge_minEig_Rv_mul_sum_norm_sq [DecidableEq p] [Nonempty n] [Nonempty p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) :
    hRv.isHermitian.minEigenvalue * (∑' k : ℕ, ‖C * (predClosedLoopF A C L) ^ k * L‖ ^ 2) ≤
      predLoss A C Qw Rv L := by
  have htsum : hRv.isHermitian.minEigenvalue *
      (∑' k : ℕ, ‖C * (predClosedLoopF A C L) ^ k * L‖ ^ 2) ≤
      predLoss A C Qw Rv L - Rv.trace := by
    rw [← tsum_mul_left]
    exact hasSum_le (predLoss_term_ge_minEig_Rv (A := A) (C := C) hQw hRv L)
      ((summable_norm_predClosedLoopF_pow_mul hQw hRv hL).mul_left _).hasSum
      (hasSum_predLoss_terms hL)
  exact htsum.trans (sub_le_self _ hRv.posSemidef.trace_nonneg)

end PredLossLowerBounds

section PredCoercivity

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

omit [DecidableEq n] in
private lemma exists_unit_eigenvector_spectralRadius [Nonempty n] (M : Matrix n n ℝ) :
    ∃ (μ : ℂ) (w : n → ℂ), ‖WithLp.toLp 2 w‖ = 1 ∧ (M.map Complex.ofRealHom) *ᵥ w = μ • w ∧
      (‖μ‖₊ : ℝ≥0∞) = spectralRadius ℂ (M.map Complex.ofRealHom) := by
  classical
  let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
  have hspec_ne : (spectrum ℂ Mℂ).Nonempty := by
    have hdeg : 0 < Mℂ.charpoly.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, Mℂ.charpoly_natDegree_eq_dim]
      exact Fintype.card_pos
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
    refine ⟨z₀, ?_⟩
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hscal : Matrix.scalar n z₀ = algebraMap ℂ (Matrix n n ℂ) z₀ := by
      ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply]
    simpa [Matrix.eval_charpoly, hscal] using hz₀
  obtain ⟨μ, hμ_spec, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
  obtain ⟨v, hv0, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hu0 : ‖u‖ ≠ 0 := fun h0 ↦ hv0 (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  let w : n → ℂ := (‖u‖⁻¹ : ℂ) • v
  refine ⟨μ, w, ?_, ?_, hμ_rad⟩
  · have hw : WithLp.toLp 2 w = (‖u‖⁻¹ : ℝ) • u := by ext i; simp [w, u, Complex.real_smul]
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hu0]
  · rw [Matrix.mulVec_smul, hv, smul_comm]

private lemma trace_predObsGramian_ge_div_one_sub_norm_sq [Nonempty n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) {μ : ℂ} {w : n → ℂ} (hw1 : ‖WithLp.toLp 2 w‖ = 1)
    (hw_eig : (predClosedLoopF A C L).map Complex.ofRealHom *ᵥ w = μ • w) :
    ‖WithLp.toLp 2 ((C.map Complex.ofRealHom) *ᵥ w)‖ ^ 2 / (1 - ‖μ‖ ^ 2) ≤
      (predObsGramian A C L).trace := by
  have hF : (predClosedLoopF A C L).IsSchurStable :=
    mem_predStabilizingGains_iff_isSchurStable.mp hL
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have : ‖WithLp.toLp 2 (0 : n → ℂ)‖ = 1 := h0 ▸ hw1; simp at this
  have hμ_lt : ‖μ‖ < 1 := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hF μ
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hw_eig⟩)
  have hden_pos : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  let X : Matrix n n ℝ := predObsGramian A C L
  have hX_def : X = Matrix.steinSeries (predClosedLoopF A C L) (Cᵀ * C) := predObsGramian_def A C L
  have hX_psd : X.PosSemidef := by
    rw [hX_def]; refine hF.posSemidef_steinSeries ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self C
  have hX_lyap : X = (predClosedLoopF A C L)ᵀ * X * predClosedLoopF A C L + Cᵀ * C := by
    rw [hX_def]
    have hstein := hF.steinLinearMap_steinSeries (Cᵀ * C)
    rw [Matrix.steinLinearMap_apply] at hstein; exact sub_eq_iff_eq_add'.mp hstein
  let Mℂ : Matrix n n ℂ := (predClosedLoopF A C L).map Complex.ofRealHom
  let Cℂ : Matrix p n ℂ := C.map Complex.ofRealHom
  let Xℂ : Matrix n n ℂ := X.map Complex.ofRealHom
  have hXℂ_lyap : Xℂ = Mℂᴴ * Xℂ * Mℂ + Cℂᴴ * Cℂ := by
    ext i j
    simpa [Xℂ, Mℂ, Cℂ, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum] using
      congrArg Complex.ofReal (congr_fun (congr_fun hX_lyap i) j)
  have hquad_eq : star w ⬝ᵥ Xℂ *ᵥ w =
      (star μ * μ) * (star w ⬝ᵥ Xℂ *ᵥ w) + star (Cℂ *ᵥ w) ⬝ᵥ (Cℂ *ᵥ w) := by
    calc star w ⬝ᵥ Xℂ *ᵥ w
        = star w ⬝ᵥ (Mℂᴴ * Xℂ * Mℂ + Cℂᴴ * Cℂ) *ᵥ w := by rw [← hXℂ_lyap]
      _ = star w ⬝ᵥ (Mℂᴴ * Xℂ * Mℂ) *ᵥ w + star w ⬝ᵥ (Cℂᴴ * Cℂ) *ᵥ w := by
          rw [Matrix.add_mulVec, dotProduct_add]
      _ = star (Mℂ *ᵥ w) ⬝ᵥ (Xℂ *ᵥ (Mℂ *ᵥ w)) + star (Cℂ *ᵥ w) ⬝ᵥ (Cℂ *ᵥ w) := by
          have h1 : star w ⬝ᵥ (Mℂᴴ * Xℂ * Mℂ) *ᵥ w = star (Mℂ *ᵥ w) ⬝ᵥ (Xℂ *ᵥ (Mℂ *ᵥ w)) := by
            rw [Matrix.mul_assoc Mℂᴴ Xℂ Mℂ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.star_mulVec]
          have h2 : star w ⬝ᵥ (Cℂᴴ * Cℂ) *ᵥ w = star (Cℂ *ᵥ w) ⬝ᵥ (Cℂ *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
          rw [h1, h2]
      _ = (star μ * μ) * (star w ⬝ᵥ Xℂ *ᵥ w) + star (Cℂ *ᵥ w) ⬝ᵥ (Cℂ *ᵥ w) := by
          rw [hw_eig]; simp only [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
            smul_eq_mul, mul_assoc, mul_left_comm]
  have hre_quad : (1 - ‖μ‖ ^ 2) * RCLike.re (star w ⬝ᵥ Xℂ *ᵥ w) =
      ‖WithLp.toLp 2 (Cℂ *ᵥ w)‖ ^ 2 := by
    have hre := congrArg RCLike.re hquad_eq
    have hμμ : star μ * μ = Complex.ofReal (‖μ‖ ^ 2) := by
      rw [RCLike.star_def, Complex.conj_mul']; simp
    have hmul_re : RCLike.re ((star μ * μ) * (star w ⬝ᵥ Xℂ *ᵥ w)) =
        ‖μ‖ ^ 2 * RCLike.re (star w ⬝ᵥ Xℂ *ᵥ w) := by
      rw [hμμ, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; rfl
    have hCw_re : RCLike.re (star (Cℂ *ᵥ w) ⬝ᵥ (Cℂ *ᵥ w)) = ‖WithLp.toLp 2 (Cℂ *ᵥ w)‖ ^ 2 := by
      rw [← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq]
    rw [map_add, hmul_re, hCw_re] at hre; linarith
  have hre_le_trace : RCLike.re (star w ⬝ᵥ Xℂ *ᵥ w) ≤ X.trace := by
    let a : n → ℝ := fun i ↦ (w i).re
    let b : n → ℝ := fun i ↦ (w i).im
    have hsplit : RCLike.re (star w ⬝ᵥ Xℂ *ᵥ w) = a ⬝ᵥ X *ᵥ a + b ⬝ᵥ X *ᵥ b := by
      simp only [RCLike.re_to_complex, Xℂ, dotProduct, Matrix.mulVec, Matrix.map_apply,
        Pi.star_apply, Complex.star_def, Complex.re_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [a, b, Complex.mul_re, Complex.mul_im]
    have hXh : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX_psd.1
    have hmax_le_tr : hXh.maxEigenvalue ≤ X.trace := by
      have htr_eq : X.trace = ∑ i : n, hXh.eigenvalues i := by
        simpa using hXh.trace_eq_sum_eigenvalues
      rw [htr_eq, hXh.maxEigenvalue_eq_sSup_range]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      exact Finset.single_le_sum (fun j _ ↦ by
        rw [hXh.eigenvalues_eq j]
        simpa using hX_psd.dotProduct_mulVec_nonneg (hXh.eigenvectorBasis j)) (Finset.mem_univ i)
    have htr_nonneg : 0 ≤ X.trace := hX_psd.trace_nonneg
    have ha_le : a ⬝ᵥ X *ᵥ a ≤ X.trace * (a ⬝ᵥ a) := (hXh.dotProduct_le_maxEigenvalue_mul a).trans
      (mul_le_mul_of_nonneg_right hmax_le_tr (dotProduct_self_star_nonneg a))
    have hb_le : b ⬝ᵥ X *ᵥ b ≤ X.trace * (b ⬝ᵥ b) := (hXh.dotProduct_le_maxEigenvalue_mul b).trans
      (mul_le_mul_of_nonneg_right hmax_le_tr (dotProduct_self_star_nonneg b))
    have hab_norm : a ⬝ᵥ a + b ⬝ᵥ b = 1 := by
      have h1 : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i : n, ‖w i‖ ^ 2 := by
        simpa using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w)
      rw [hw1, one_pow] at h1
      have h2 : ∑ i : n, ‖w i‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
        simp only [dotProduct, a, b, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [← Finset.sum_add_distrib]
      linarith
    rw [hsplit]; nlinarith
  rw [div_le_iff₀ hden_pos]; nlinarith

private lemma c_mulVec_ne_zero_of_isObservable_of_eigenvector {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} (hobs : Matrix.IsObservable A C) (G : Matrix n p ℝ)
    {μ : ℂ} {w : n → ℂ} (hw0 : w ≠ 0)
    (hw_eig : (predClosedLoopF A C G).map Complex.ofRealHom *ᵥ w = μ • w) :
    (C.map Complex.ofRealHom) *ᵥ w ≠ 0 := by
  intro hCw
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let Cℂ : Matrix p n ℂ := C.map Complex.ofRealHom
  let Gℂ : Matrix n p ℂ := G.map Complex.ofRealHom
  have hAw : Aℂ *ᵥ w = μ • w := by
    have hsub : Aℂ *ᵥ w - Gℂ *ᵥ (Cℂ *ᵥ w) = μ • w := by
      simpa [Aℂ, Cℂ, Gℂ, predClosedLoopF_def, Matrix.map_sub, Matrix.map_mul,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hw_eig
    rwa [hCw, Matrix.mulVec_zero, sub_zero] at hsub
  have hCAk : ∀ k : ℕ, (Cℂ * Aℂ ^ k) *ᵥ w = 0 := fun k ↦ by
    induction k with
    | zero => simpa using hCw
    | succ k ih =>
      calc (Cℂ * Aℂ ^ (k + 1)) *ᵥ w = (Cℂ * Aℂ ^ k) *ᵥ (Aℂ *ᵥ w) := by
            rw [pow_succ, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = μ • ((Cℂ * Aℂ ^ k) *ᵥ w) := by rw [hAw, Matrix.mulVec_smul]
        _ = 0 := by rw [ih, smul_zero]
  have hCAk_map : ∀ k : ℕ, Cℂ * Aℂ ^ k = (C * A ^ k).map Complex.ofRealHom := fun k ↦ by
    simp [Cℂ, Aℂ, Matrix.map_mul, Matrix.map_pow]
  let a : n → ℝ := fun i ↦ (w i).re
  let b : n → ℝ := fun i ↦ (w i).im
  have ha0 : a = 0 := Matrix.isObservable_iff_forall_eq_zero.mp hobs a fun k ↦ by
    ext i; have hk := congr_fun (hCAk k) i; rw [hCAk_map k] at hk
    simpa [a, Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re hk
  have hb0 : b = 0 := Matrix.isObservable_iff_forall_eq_zero.mp hobs b fun k ↦ by
    ext i; have hk := congr_fun (hCAk k) i; rw [hCAk_map k] at hk
    simpa [b, Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im hk
  exact hw0 (funext fun i ↦ Complex.ext (congr_fun ha0 i) (congr_fun hb0 i))

private lemma tendsto_finset_sum_add {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) (f : ι → α → M) {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_add {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun a ↦ ∑ j ∈ s, f j a) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_finset_sum_add s f fun j hj ↦ (hf j hj).continuousAt

private lemma tendsto_predLoss_atTop_of_bounded_of_spectralRadius {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℕ → Matrix n p ℝ} (hL : ∀ j, L j ∈ predStabilizingGains A C)
    (hbdd : ∃ R : ℝ, ∀ j, ‖L j‖ ≤ R)
    (hrho : Tendsto (fun j ↦ spectralRadius ℂ ((predClosedLoopF A C (L j)).map Complex.ofRealHom))
      atTop (𝓝 1)) :
    Tendsto (fun j ↦ predLoss A C Qw Rv (L j)) atTop atTop := by
  have hne : Nonempty n := by
    by_contra h; have : IsEmpty n := not_nonempty_iff.mp h
    have h0 : ∀ j, spectralRadius ℂ ((predClosedLoopF A C (L j)).map Complex.ofRealHom) = 0 :=
      fun j ↦ by simp [Subsingleton.elim ((predClosedLoopF A C (L j)).map Complex.ofRealHom) 0]
    simp_rw [h0] at hrho; exact one_ne_zero (tendsto_nhds_unique hrho tendsto_const_nhds)
  obtain ⟨R, hR⟩ := hbdd
  let K : Set (Matrix n p ℝ × EuclideanSpace ℂ n) :=
    Metric.closedBall (0 : Matrix n p ℝ) R ×ˢ Metric.sphere (0 : EuclideanSpace ℂ n) 1
  have hK_comp : IsCompact K :=
    (ProperSpace.isCompact_closedBall 0 R).prod (isCompact_sphere 0 1)
  let E : Set (Matrix n p ℝ × EuclideanSpace ℂ n) :=
    {p ∈ K | ((predClosedLoopF A C p.1).map Complex.ofRealHom) *ᵥ p.2.ofLp =
      (star p.2.ofLp ⬝ᵥ (((predClosedLoopF A C p.1).map Complex.ofRealHom) *ᵥ p.2.ofLp)) •
        p.2.ofLp}
  have hofLp_cont : Continuous (fun w : EuclideanSpace ℂ n ↦ w.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ)
  have hf1_cont : Continuous (fun q : Matrix n p ℝ × EuclideanSpace ℂ n ↦
      ((predClosedLoopF A C q.1).map Complex.ofRealHom) *ᵥ q.2.ofLp) := by
    refine continuous_pi fun i ↦ continuous_finset_sum_add Finset.univ _ fun j _ ↦
      Continuous.mul ?_ ((continuous_apply j).comp (hofLp_cont.comp continuous_snd))
    refine Complex.continuous_ofReal.comp ?_
    simp_rw [predClosedLoopF_apply, Matrix.sub_apply, Matrix.mul_apply]
    refine continuous_const.sub (continuous_finset_sum_add Finset.univ _ fun r _ ↦ ?_)
    have hrow : Continuous (fun M : Matrix n p ℝ ↦ M i) := continuous_apply i
    exact ((continuous_apply r).comp (hrow.comp continuous_fst)).mul continuous_const
  have hf2_cont : Continuous (fun q : Matrix n p ℝ × EuclideanSpace ℂ n ↦
      (star q.2.ofLp ⬝ᵥ (((predClosedLoopF A C q.1).map Complex.ofRealHom) *ᵥ q.2.ofLp)) •
        q.2.ofLp) := by
    refine continuous_pi fun i ↦ Continuous.mul
      (continuous_finset_sum_add Finset.univ _ fun j _ ↦ Continuous.mul
        (continuous_star.comp ((continuous_apply j).comp (hofLp_cont.comp continuous_snd)))
        ((continuous_apply j).comp hf1_cont))
      ((continuous_apply i).comp (hofLp_cont.comp continuous_snd))
  have hE_comp : IsCompact E := hK_comp.of_isClosed_subset
    (hK_comp.isClosed.inter (isClosed_eq hf1_cont hf2_cont)) fun _ h ↦ h.1
  let φ : Matrix n p ℝ × EuclideanSpace ℂ n → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 ((C.map Complex.ofRealHom) *ᵥ p.2.ofLp)‖ ^ 2
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > 0, ∀ p ∈ E, c₀ ≤ φ p := by
    by_cases hE_ne : E.Nonempty
    · obtain ⟨p₀, hp₀E, hp₀_min⟩ := hE_comp.exists_isMinOn hE_ne hφ_cont.continuousOn
      have hw0 : p₀.2.ofLp ≠ 0 := fun h0 ↦ by
        have hs : ‖p₀.2‖ = 1 := by simpa [K] using hp₀E.1.2
        have h0' : ‖p₀.2‖ = 0 := by have : p₀.2 = 0 := congrArg (WithLp.toLp 2) h0; simp [this]
        linarith
      have hCw0 := c_mulVec_ne_zero_of_isObservable_of_eigenvector hobs p₀.1 hw0 hp₀E.2
      have hφ0_pos : 0 < φ p₀ := by
        dsimp [φ]; positivity [norm_pos_iff.mpr (show WithLp.toLp 2 ((C.map Complex.ofRealHom) *ᵥ
          p₀.2.ofLp) ≠ 0 from fun h ↦ hCw0 (congrArg WithLp.ofLp h))]
      exact ⟨φ p₀, hφ0_pos, fun p hp ↦ hp₀_min hp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
      exact ⟨1, zero_lt_one, fun p hp ↦ by simp [hE_ne] at hp⟩
  choose μ w hw1 hw_eig hμ_rad using
    fun j ↦ exists_unit_eigenvector_spectralRadius (predClosedLoopF A C (L j))
  have hmemE : ∀ j : ℕ, (L j, WithLp.toLp 2 (w j)) ∈ E := fun j ↦ by
    refine ⟨⟨by simpa [dist_zero_right] using hR j, by simpa using hw1 j⟩, ?_⟩
    have hinner : star (w j) ⬝ᵥ (w j) = 1 := by
      have h1 : RCLike.re (star (w j) ⬝ᵥ w j) = ‖WithLp.toLp 2 (w j)‖ ^ 2 := by
        rw [← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq]
      have him : (star (w j) ⬝ᵥ w j).im = 0 := by simp [dotProduct, Complex.im_sum, mul_comm]
      rw [hw1 j, one_pow] at h1; exact Complex.ext h1 him
    have hcoef : star (w j) ⬝ᵥ
        (((predClosedLoopF A C (L j)).map Complex.ofRealHom) *ᵥ w j) = μ j := by
      rw [hw_eig j, dotProduct_smul, hinner, smul_eq_mul, mul_one]
    rw [hcoef]; exact hw_eig j
  have hnorm_tendsto : Tendsto (fun j ↦ ‖μ j‖) atTop (𝓝 1) := by
    have htoReal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hrho
    have heq_fn : (fun j ↦ (spectralRadius ℂ ((predClosedLoopF A C (L j)).map
        Complex.ofRealHom)).toReal) = fun j ↦ ‖μ j‖ := by
      ext j; rw [← hμ_rad j, ENNReal.coe_toReal, coe_nnNorm]
    simpa [Function.comp_def, heq_fn] using htoReal
  have hden_tendsto : Tendsto (fun j ↦ 1 - ‖μ j‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hnorm_tendsto.pow 2)
  have hden_pos : ∀ j : ℕ, 0 < 1 - ‖μ j‖ ^ 2 := fun j ↦ by
    have hw0 : w j ≠ 0 := fun h0 ↦ by
      have : ‖WithLp.toLp 2 (0 : n → ℂ)‖ = 1 := h0 ▸ hw1 j; simp at this
    have hμ_lt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp
      (mem_predStabilizingGains_iff_isSchurStable.mp (hL j)) (μ j)
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w j, hw0, hw_eig j⟩)
    nlinarith [norm_nonneg (μ j)]
  have hquot_tendsto : Tendsto (fun j ↦ c₀ / (1 - ‖μ j‖ ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀_pos
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden_tendsto,
        Eventually.of_forall hden_pos⟩))
  have hQw_pos : 0 < hQw.isHermitian.minEigenvalue := hQw.minEigenvalue_pos
  refine tendsto_atTop_mono (fun j ↦ ?_) (hquot_tendsto.const_mul_atTop hQw_pos)
  have h1 : c₀ / (1 - ‖μ j‖ ^ 2) ≤ (predObsGramian A C (L j)).trace :=
    (div_le_div_iff_of_pos_right (hden_pos j)).mpr (hc₀_le _ (hmemE j)) |>.trans
      (trace_predObsGramian_ge_div_one_sub_norm_sq (hL j) (hw1 j) (hw_eig j))
  exact (mul_le_mul_of_nonneg_left h1 hQw_pos.le).trans
    (predLoss_ge_minEig_mul_trace_predObsGramian hQw hRv (hL j))

private lemma matrix_pow_sub_pow {R m : Type*} [Ring R] [Fintype m] [DecidableEq m]
    (M F : Matrix m m R) (k : ℕ) :
    M ^ k - F ^ k = ∑ s ∈ Finset.range k, M ^ s * (M - F) * F ^ (k - 1 - s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : M ^ (k + 1) - F ^ (k + 1) = (M ^ k - F ^ k) * F + M ^ k * (M - F) := by
      simp [pow_succ, Matrix.sub_mul, Matrix.mul_sub]
    rw [hsplit, ih, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    have hexp : k - 1 - s + 1 = k - s := by omega
    simp [Matrix.mul_assoc, ← pow_succ, hexp]

private lemma tendsto_predLoss_atTop_of_norm_atTop_aux [Nonempty n] [Nonempty p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℕ → Matrix n p ℝ} (hL : ∀ j, L j ∈ predStabilizingGains A C)
    (hnorm : Tendsto (fun j ↦ ‖L j‖) atTop atTop) :
    Tendsto (fun j ↦ predLoss A C Qw Rv (L j)) atTop atTop := by
  classical
  by_contra hnot
  rw [tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨B, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hnorm_φ : Tendsto (fun m ↦ ‖L (φ m)‖) atTop atTop := hnorm.comp hφ_mono.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hnorm_φ.eventually_gt_atTop 1)
  let Lbar : ℕ → Matrix n p ℝ := fun m ↦ ‖L (φ (m + N₀))‖⁻¹ • L (φ (m + N₀))
  have hLbar_sphere : ∀ m, Lbar m ∈ Metric.sphere (0 : Matrix n p ℝ) 1 := fun m ↦ by
    have hpos : 0 < ‖L (φ (m + N₀))‖ := by linarith [hN₀ (m + N₀) (Nat.le_add_left N₀ m)]
    simp [Lbar, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨Lstar, hLstar_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_sphere (0 : Matrix n p ℝ) 1).tendsto_subseq hLbar_sphere
  let idx : ℕ → ℕ := fun m ↦ φ (ψ m + N₀)
  let G : ℕ → Matrix n p ℝ := fun m ↦ L (idx m)
  let α : ℕ → ℝ := fun m ↦ ‖G m‖
  let Gbar : ℕ → Matrix n p ℝ := fun m ↦ (α m)⁻¹ • G m
  have hα_pos : ∀ m, 0 < α m := fun m ↦ by linarith [hN₀ (ψ m + N₀) (Nat.le_add_left N₀ (ψ m))]
  have hα_top : Tendsto α atTop atTop :=
    hnorm_φ.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
  have hG_eq : ∀ m, G m = α m • Gbar m := fun m ↦ by
    simp [Gbar, smul_smul, mul_inv_cancel₀ (hα_pos m).ne']
  have hLstar_ne : Lstar ≠ 0 := fun h0 ↦ by
    have hnorm1 : ‖Lstar‖ = 1 := by simpa using hLstar_mem
    simp [h0] at hnorm1
  let Lseq : ℕ → ℕ → Matrix p p ℝ := fun m k ↦ C * (predClosedLoopF A C (G m)) ^ k * Gbar m
  let K₀ : ℝ := max (max B 0 / hRv.isHermitian.minEigenvalue) 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hLseq_bound : ∀ m k : ℕ, ‖Lseq m k‖ ≤ K₀ / α m := fun m k ↦ by
    have hμ : 0 < hRv.isHermitian.minEigenvalue := hRv.minEigenvalue_pos
    have hloss_le : predLoss A C Qw Rv (G m) ≤ B := (hφ_lt (ψ m + N₀)).le
    have hsum_ge := predLoss_ge_minEig_Rv_mul_sum_norm_sq hQw hRv (hL (idx m))
    have hterm_le := (summable_norm_predClosedLoopF_pow_mul hQw hRv (hL (idx m))).le_tsum
      k fun _ _ ↦ sq_nonneg _
    have hprod_sq : (α m * ‖Lseq m k‖) ^ 2 ≤ K₀ ^ 2 := by
      have heq : ‖C * (predClosedLoopF A C (G m)) ^ k * G m‖ = α m * ‖Lseq m k‖ := by
        have hvec : C * (predClosedLoopF A C (G m)) ^ k * G m = α m • Lseq m k := by
          conv_lhs => arg 2; rw [hG_eq m]
          simp [Lseq, Matrix.mul_smul]
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_pos m).le]
      rw [← heq]
      have h1 : hRv.isHermitian.minEigenvalue * ‖C * (predClosedLoopF A C (G m)) ^ k * G m‖ ^ 2 ≤
          max B 0 := (mul_le_mul_of_nonneg_left hterm_le hμ.le).trans
        (hsum_ge.trans (hloss_le.trans (le_max_left B 0)))
      have h2 := (le_div_iff₀' hμ).mpr h1
      have h3 : max B 0 / hRv.isHermitian.minEigenvalue ≤ K₀ := by
        dsimp only [K₀]; exact le_max_left _ _
      have hK1 : 1 ≤ K₀ := by dsimp only [K₀]; exact le_max_right _ _
      nlinarith [sq_nonneg (‖C * (predClosedLoopF A C (G m)) ^ k * G m‖)]
    rw [le_div_iff₀' (hα_pos m)]; nlinarith [hα_pos m, norm_nonneg (Lseq m k)]
  have hrec : ∀ m k : ℕ, Lseq m k = C * A ^ k * Gbar m -
      α m • ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Gbar m) := fun m k ↦ by
    have hexp := matrix_pow_sub_pow (predClosedLoopF A C (G m)) A k
    have hdiff : predClosedLoopF A C (G m) - A = -(α m • (Gbar m * C)) := by
      rw [predClosedLoopF_def, hG_eq m, Matrix.smul_mul]; abel
    rw [hdiff] at hexp
    have hpow : (predClosedLoopF A C (G m)) ^ k = A ^ k - α m • ∑ s ∈ Finset.range k,
        (predClosedLoopF A C (G m)) ^ s * Gbar m * C * A ^ (k - 1 - s) := by
      have hsum : ∑ s ∈ Finset.range k,
          (predClosedLoopF A C (G m)) ^ s * (-(α m • (Gbar m * C))) * A ^ (k - 1 - s) =
          -(α m • ∑ s ∈ Finset.range k,
            (predClosedLoopF A C (G m)) ^ s * Gbar m * C * A ^ (k - 1 - s)) := by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.mul_assoc]
      rw [sub_eq_iff_eq_add.mp hexp, hsum, add_comm, sub_eq_add_neg]
    have hlhs : Lseq m k = C * A ^ k * Gbar m - C * (α m • ∑ s ∈ Finset.range k,
        (predClosedLoopF A C (G m)) ^ s * Gbar m * C * A ^ (k - 1 - s)) * Gbar m := by
      dsimp only [Lseq]; rw [hpow, Matrix.mul_sub, Matrix.sub_mul]
    have hrhs : C * (α m • ∑ s ∈ Finset.range k,
          (predClosedLoopF A C (G m)) ^ s * Gbar m * C * A ^ (k - 1 - s)) * Gbar m =
        α m • ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Gbar m) := by
      rw [Matrix.mul_smul C, Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [Lseq]; simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs]
  have hex_p : ∃ k : ℕ, C * A ^ k * Lstar ≠ 0 := by
    by_contra hall; push Not at hall; apply hLstar_ne; ext i j
    exact congr_fun (Matrix.isObservable_iff_forall_eq_zero.mp hobs (fun r ↦ Lstar r j) fun k ↦ by
      ext r; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using
        congr_fun (congr_fun (hall k) r) j) i
  let p₀ : ℕ := Nat.find hex_p
  have hp₀_ne : C * A ^ p₀ * Lstar ≠ 0 := Nat.find_spec hex_p
  have hp₀_min : ∀ s < p₀, C * A ^ s * Lstar = 0 := fun s hs ↦ by
    by_contra hne0; exact Nat.find_min hex_p hs hne0
  let Δ : ℕ → Matrix n p ℝ := fun m ↦ Gbar m - Lstar
  have hΔ_bound : ∀ k < p₀, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ m : ℕ, ‖C * A ^ k * Δ m‖ ≤ Ck / α m := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkp
      have hGbar_eq : ∀ m, C * A ^ k * Gbar m = C * A ^ k * Δ m := fun m ↦ by
        simp [Δ, Matrix.mul_sub, hp₀_min k hkp]
      choose Csub hCsub_nn hCsub_le using fun s (hs : s < k) ↦ ih s hs (hs.trans hkp)
      let Ck : ℝ := K₀ + ∑ s ∈ (Finset.range k).attach,
        K₀ * Csub (k - 1 - s.1) (by have := Finset.mem_range.mp s.2; omega)
      refine ⟨Ck, add_nonneg hK₀_pos.le (Finset.sum_nonneg fun s _ ↦
        mul_nonneg hK₀_pos.le (hCsub_nn _ _)), fun m ↦ ?_⟩
      have hrearr : C * A ^ k * Δ m = Lseq m k +
          α m • ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Δ m) := by
        have hr := hrec m k; rw [hGbar_eq m] at hr
        have hsum_eq : ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Gbar m) =
            ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Δ m) :=
          Finset.sum_congr rfl fun s hs ↦ by
            have hsk : s < k := Finset.mem_range.mp hs
            simp [Δ, Matrix.mul_sub, hp₀_min (k - 1 - s) (by omega)]
        rw [hsum_eq] at hr; exact eq_add_of_sub_eq hr.symm
      rw [hrearr]
      have hsum_norm : ‖α m • ∑ s ∈ Finset.range k, Lseq m s * (C * A ^ (k - 1 - s) * Δ m)‖ ≤
          (∑ s ∈ (Finset.range k).attach,
            K₀ * Csub (k - 1 - s.1) (by have := Finset.mem_range.mp s.2; omega)) / α m := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_pos m).le, Finset.sum_div]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hα_pos m).le).trans ?_
        rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range k)]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hsk : s.1 < k := Finset.mem_range.mp s.2
        have h1 : ‖Lseq m s.1 * (C * A ^ (k - 1 - s.1) * Δ m)‖ ≤
            (K₀ / α m) * (Csub (k - 1 - s.1) (by omega) / α m) :=
          (norm_mul_le _ _).trans (mul_le_mul (hLseq_bound m s.1)
            (hCsub_le (k - 1 - s.1) (by omega) m) (norm_nonneg _)
            (div_nonneg hK₀_pos.le (hα_pos m).le))
        have h2 : α m * ((K₀ / α m) * (Csub (k - 1 - s.1) (by omega) / α m)) =
            K₀ * Csub (k - 1 - s.1) (by omega) / α m := by field_simp [(hα_pos m).ne']
        exact (mul_le_mul_of_nonneg_left h1 (hα_pos m).le).trans h2.le
      rw [add_div]; exact (norm_add_le _ _).trans (add_le_add (hLseq_bound m k) hsum_norm)
  choose Csub hCsub_nn hCsub_le using hΔ_bound
  have hLseq_p₀_lim : Tendsto (fun m ↦ Lseq m p₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ hLseq_bound m p₀)
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hα_top).const_mul K₀))
  have hmain_lim : Tendsto (fun m ↦ C * A ^ p₀ * Gbar m) atTop (𝓝 (C * A ^ p₀ * Lstar)) :=
    (show Continuous fun X : Matrix n p ℝ ↦ C * A ^ p₀ * X by fun_prop).continuousAt.tendsto.comp
      hψ_lim
  have htail_lim : Tendsto (fun m ↦
      α m • ∑ s ∈ Finset.range p₀, Lseq m s * (C * A ^ (p₀ - 1 - s) * Gbar m)) atTop (𝓝 0) := by
    let Ctot : ℝ := ∑ s ∈ (Finset.range p₀).attach,
      K₀ * Csub (p₀ - 1 - s.1) (by have := Finset.mem_range.mp s.2; omega)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun m ↦ Ctot / α m) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hα_top).const_mul Ctot))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_pos m).le]
    have h1 : ‖∑ s ∈ Finset.range p₀, Lseq m s * (C * A ^ (p₀ - 1 - s) * Gbar m)‖ ≤
        ∑ s ∈ (Finset.range p₀).attach,
          (K₀ * Csub (p₀ - 1 - s.1) (by have := Finset.mem_range.mp s.2; omega)) / α m ^ 2 := by
      rw [← Finset.sum_attach (Finset.range p₀)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      have hsp : s.1 < p₀ := Finset.mem_range.mp s.2
      have hsub_lt : p₀ - 1 - s.1 < p₀ := by omega
      have heq_Δ : C * A ^ (p₀ - 1 - s.1) * Gbar m = C * A ^ (p₀ - 1 - s.1) * Δ m := by
        simp [Δ, Matrix.mul_sub, hp₀_min (p₀ - 1 - s.1) hsub_lt]
      rw [heq_Δ]
      have hmul := (norm_mul_le _ _).trans (mul_le_mul (hLseq_bound m s.1)
        (hCsub_le (p₀ - 1 - s.1) hsub_lt m) (norm_nonneg _)
        (div_nonneg hK₀_pos.le (hα_pos m).le))
      have hdiv : (K₀ / α m) * (Csub (p₀ - 1 - s.1) hsub_lt / α m) =
          (K₀ * Csub (p₀ - 1 - s.1) hsub_lt) / α m ^ 2 := by ring
      rwa [hdiv] at hmul
    have h2 : α m * ∑ s ∈ (Finset.range p₀).attach, (K₀ * Csub (p₀ - 1 - s.1)
        (by have := Finset.mem_range.mp s.2; omega)) / α m ^ 2 = Ctot / α m := by
      dsimp only [Ctot]; rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ ↦ by field_simp [(hα_pos m).ne']
    exact (mul_le_mul_of_nonneg_left h1 (hα_pos m).le).trans h2.le
  have hdiff_lim : Tendsto (fun m ↦ Lseq m p₀) atTop (𝓝 (C * A ^ p₀ * Lstar - 0)) := by
    simp_rw [hrec _ p₀]; exact hmain_lim.sub htail_lim
  rw [sub_zero] at hdiff_lim; exact hp₀_ne (tendsto_nhds_unique hdiff_lim hLseq_p₀_lim)

private lemma tendsto_predLoss_atTop_of_norm_atTop {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℕ → Matrix n p ℝ} (hL : ∀ j, L j ∈ predStabilizingGains A C)
    (hnorm : Tendsto (fun j ↦ ‖L j‖) atTop atTop) :
    Tendsto (fun j ↦ predLoss A C Qw Rv (L j)) atTop atTop := by
  by_cases hn : Nonempty n
  · by_cases hp : Nonempty p
    · exact @tendsto_predLoss_atTop_of_norm_atTop_aux n p _ _ _ hn hp A C Qw Rv hobs hQw hRv
        L hL hnorm
    · have : IsEmpty p := not_nonempty_iff.mp hp
      have h0 : ∀ j, ‖L j‖ = 0 := fun j ↦ by simp [Subsingleton.elim (L j) 0]
      simp_rw [h0] at hnorm
      exact False.elim (not_tendsto_nhds_of_tendsto_atTop hnorm 0 tendsto_const_nhds)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : ∀ j, ‖L j‖ = 0 := fun j ↦ by simp [Subsingleton.elim (L j) 0]
    simp_rw [h0] at hnorm
    exact False.elim (not_tendsto_nhds_of_tendsto_atTop hnorm 0 tendsto_const_nhds)

/-- **Expanded Coercivity Lemma, Part 1** (`\label{thm:coercivity_J_G}`(1)): if $(A, C)$ is
observable, $Q_w \succ 0$, and $R_v \succ 0$, then $J_{\mathrm{pred}}(L_j) \to \infty$ along any
sequence $L_j \in \tilde{\mathcal{S}}$ with $\rho(A - L_j C) \to 1^-$ or $\|L_j\|_F \to \infty$. -/
theorem tendsto_predLoss_atTop_of_isObservable {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℕ → Matrix n p ℝ} (hL : ∀ j, L j ∈ predStabilizingGains A C)
    (hdiv : Tendsto (fun j ↦ spectralRadius ℂ ((predClosedLoopF A C (L j)).map Complex.ofRealHom))
        atTop (𝓝 1) ∨
      Tendsto (fun j ↦ ‖L j‖) atTop atTop) :
    Tendsto (fun j ↦ predLoss A C Qw Rv (L j)) atTop atTop := by
  classical
  rcases hdiv with hrho | hnorm
  · by_cases hbdd : ∃ R : ℝ, ∀ j, ‖L j‖ ≤ R
    · exact tendsto_predLoss_atTop_of_bounded_of_spectralRadius hobs hQw hRv hL hbdd hrho
    · rw [tendsto_atTop]; intro B; by_contra hnot; rw [Filter.not_eventually] at hnot
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hnot
      by_cases hφ_bdd : ∃ R : ℝ, ∀ m, ‖L (φ m)‖ ≤ R
      · have hlim := tendsto_predLoss_atTop_of_bounded_of_spectralRadius hobs hQw hRv
          (fun m ↦ hL (φ m)) hφ_bdd (hrho.comp hφ_mono.tendsto_atTop)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop B)
        exact (hφ_lt M) (hM M le_rfl)
      · push Not at hφ_bdd
        have hex_ψ : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ (k : ℝ) < ‖L (φ m)‖ := fun k ↦ by
          obtain ⟨m₀, hm₀⟩ := hφ_bdd (max (k : ℝ) (∑ i ∈ Finset.range k, ‖L (φ i)‖))
          have hkm : k ≤ m₀ := by
            by_contra hlt; push Not at hlt
            have hle_sum : ‖L (φ m₀)‖ ≤ ∑ i ∈ Finset.range k, ‖L (φ i)‖ :=
              Finset.single_le_sum (f := fun i ↦ ‖L (φ i)‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)
            linarith [le_max_right (k : ℝ) (∑ i ∈ Finset.range k, ‖L (φ i)‖)]
          exact ⟨m₀, hkm, lt_of_le_of_lt (le_max_left _ _) hm₀⟩
        let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_ψ 0)) fun _ prev ↦
          Classical.choose (hex_ψ (prev + 1))
        have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
          have hk := (Classical.choose_spec (hex_ψ (ψ k + 1))).1
          change ψ k < Classical.choose (hex_ψ (ψ k + 1)); omega
        have hψ_norm : Tendsto (fun k ↦ ‖L (φ (ψ k))‖) atTop atTop := by
          refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
          cases k with
          | zero => exact (Classical.choose_spec (hex_ψ 0)).2.le
          | succ k =>
            have hk1 := (Classical.choose_spec (hex_ψ (ψ k + 1))).2
            have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((ψ k + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_succ (hψ_strict.id_le k)
            exact hk2.trans hk1.le
        obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_predLoss_atTop_of_norm_atTop hobs hQw hRv
          (fun k ↦ hL (φ (ψ k))) hψ_norm).eventually_ge_atTop B)
        exact (hφ_lt (ψ M)) (hM M le_rfl)
  · exact tendsto_predLoss_atTop_of_norm_atTop hobs hQw hRv hL hnorm

end PredCoercivity

section InnovCoercivity

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

private lemma spectralRadius_mul_le {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℂ) (Y : Matrix b a ℂ) :
    spectralRadius ℂ (X * Y) ≤ spectralRadius ℂ (Y * X) := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · obtain ⟨v, hv0, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hYv0 : Y *ᵥ v ≠ 0 := fun h0 ↦
      smul_ne_zero hμ0 hv0 (by rw [← hv, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
    have heig : (Y * X) *ᵥ (Y *ᵥ v) = μ • (Y *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le μ (le_iSup_of_le
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨Y *ᵥ v, hYv0, heig⟩) le_rfl)

private lemma spectralRadius_mul_comm {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℂ) (Y : Matrix b a ℂ) :
    spectralRadius ℂ (X * Y) = spectralRadius ℂ (Y * X) :=
  le_antisymm (spectralRadius_mul_le X Y) (spectralRadius_mul_le Y X)

/-- **Expanded Coercivity Lemma, Part 2** (`\label{thm:coercivity_J_G}`(2) and
`\label{Lemma:coercivity}`): if $(A, C A)$ is observable, $Q_w \succ 0$, and $R_v \succ 0$, then
$J_{\mathrm{innov}}(L_j) \to \infty$ along any sequence $L_j \in \mathcal{S}$ with
$\rho(F(L_j)) \to 1^-$ or $\|L_j\|_F \to \infty$. -/
theorem tendsto_innovLoss_atTop_of_isObservable_mul {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℕ → Matrix n p ℝ} (hL : ∀ j, L j ∈ stabilizingGains A C)
    (hdiv : Tendsto (fun j ↦ spectralRadius ℂ ((closedLoopF A C (L j)).map Complex.ofRealHom))
        atTop (𝓝 1) ∨
      Tendsto (fun j ↦ ‖L j‖) atTop atTop) :
    Tendsto (fun j ↦ innovLoss A C Qw Rv (L j)) atTop atTop := by
  by_cases hn : Nonempty n
  · rw [funext fun j ↦ innovLoss_eq_predLoss Qw Rv (hL j)]
    refine tendsto_predLoss_atTop_of_isObservable (isObservable_of_isObservable_mul hobs) hQw hRv
      (fun j ↦ mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp (hL j)) ?_
    rcases hdiv with hrho | hnorm
    · left
      have heq : ∀ j, spectralRadius ℂ ((closedLoopF A C (L j)).map Complex.ofRealHom) =
          spectralRadius ℂ ((predClosedLoopF A C (A * L j)).map Complex.ofRealHom) := fun j ↦ by
        have h1 : (closedLoopF A C (L j)).map Complex.ofRealHom =
            ((1 - L j * C).map Complex.ofRealHom) * (A.map Complex.ofRealHom) := by
          rw [closedLoopF_def, Matrix.map_mul]
        have h2 : (predClosedLoopF A C (A * L j)).map Complex.ofRealHom =
            (A.map Complex.ofRealHom) * ((1 - L j * C).map Complex.ofRealHom) := by
          have hp : predClosedLoopF A C (A * L j) = A * (1 - L j * C) := by
            simp [predClosedLoopF_def, Matrix.mul_sub, Matrix.mul_assoc]
          rw [hp, Matrix.map_mul]
        rw [h1, h2]; exact spectralRadius_mul_comm _ _
      simpa [heq] using hrho
    · right
      obtain ⟨u, hu⟩ := isUnit_of_isObservable_mul hobs
      have hAinv : (↑u⁻¹ : Matrix n n ℝ) * A = 1 := by simp [← hu]
      let M : ℝ := max ‖(↑u⁻¹ : Matrix n n ℝ)‖ 1
      have hM : 0 < M := by positivity
      refine tendsto_atTop_mono (fun j ↦ (div_le_iff₀' hM).mpr ?_) (hnorm.atTop_div_const hM)
      have h1 : ‖L j‖ ≤ ‖(↑u⁻¹ : Matrix n n ℝ)‖ * ‖A * L j‖ := by
        conv_lhs => rw [show L j = (↑u⁻¹ : Matrix n n ℝ) * (A * L j) by
          rw [← Matrix.mul_assoc, hAinv, Matrix.one_mul]]
        exact Matrix.frobenius_norm_mul _ _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rcases hdiv with hrho | hnorm
    · have h0 : ∀ j, spectralRadius ℂ ((closedLoopF A C (L j)).map Complex.ofRealHom) = 0 :=
        fun j ↦ by simp [Subsingleton.elim ((closedLoopF A C (L j)).map Complex.ofRealHom) 0]
      simp_rw [h0] at hrho
      exact False.elim (one_ne_zero (tendsto_nhds_unique hrho tendsto_const_nhds))
    · have h0 : ∀ j, ‖L j‖ = 0 := fun j ↦ by simp [Subsingleton.elim (L j) 0]
      simp_rw [h0] at hnorm
      exact False.elim (not_tendsto_nhds_of_tendsto_atTop hnorm 0 tendsto_const_nhds)

private lemma exists_mem_of_rel {α β : Type*} {r : α → β → Prop} {s : Multiset α}
    {t : Multiset β} (h : Multiset.Rel r s t) {a : α} (ha : a ∈ s) : ∃ b ∈ t, r a b := by
  induction h with
  | zero => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases Multiset.mem_cons.mp ha with rfl | hmem
    · exact ⟨y, Multiset.mem_cons_self _ _, hxy⟩
    · obtain ⟨b, hb, hrb⟩ := ih hmem; exact ⟨b, Multiset.mem_cons_of_mem hb, hrb⟩

private lemma mem_charpoly_roots_iff_mem_spectrum (M : Matrix n n ℝ) (μ : ℂ) :
    μ ∈ (M.map Complex.ofRealHom).charpoly.roots ↔ μ ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
  let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
  have hscal : Matrix.scalar n μ = algebraMap ℂ (Matrix n n ℂ) μ := by
    ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Polynomial.mem_roots (Matrix.charpoly_monic Mℂ).ne_zero, Polynomial.IsRoot,
    Matrix.eval_charpoly, hscal, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

private lemma continuous_closedLoopF_entry (A : Matrix n n ℝ) (C : Matrix p n ℝ) (i j : n) :
    Continuous (fun L : Matrix n p ℝ ↦ closedLoopF A C L i j) := by
  have hrow : Continuous (fun M : Matrix n p ℝ ↦ M i) := continuous_apply i
  simp_rw [closedLoopF_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  refine continuous_finset_sum_add Finset.univ _ fun k _ ↦ Continuous.mul ?_ continuous_const
  exact continuous_const.sub (continuous_finset_sum_add Finset.univ _ fun r _ ↦
    ((continuous_apply r).comp hrow).mul continuous_const)

private lemma tendsto_innovLoss_of_tendsto [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {Lstar : Matrix n p ℝ}
    (hLstar : Lstar ∈ stabilizingGains A C) {u : ℕ → Matrix n p ℝ}
    (hu : ∀ j, u j ∈ stabilizingGains A C) (hu_lim : Tendsto u atTop (𝓝 Lstar)) :
    Tendsto (fun j ↦ innovLoss A C Qw Rv (u j)) atTop (𝓝 (innovLoss A C Qw Rv Lstar)) := by
  classical
  let K : Matrix n p ℝ → Matrix (n × n) (n × n) ℝ := fun L a b ↦
    (if a = b then (1 : ℝ) else 0) - closedLoopF A C L a.1 b.1 * closedLoopF A C L a.2 b.2
  have hK_mulVec : ∀ L (X : Matrix n n ℝ) (a : n × n), (K L *ᵥ fun b ↦ X b.1 b.2) a =
      (X - closedLoopF A C L * X * (closedLoopF A C L)ᵀ) a.1 a.2 := fun L X ⟨i₁, j₁⟩ ↦ by
    simp only [K, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    congr 1
    · rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hi₂; simp [hi₂.symm]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hdet : ∀ {L : Matrix n p ℝ}, L ∈ stabilizingGains A C → (K L).det ≠ 0 := by
    intro L hL h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hF := mem_stabilizingGains_iff_isSchurStable.mp hL
    let X : Matrix n n ℝ := fun i j ↦ v (i, j)
    have hX : X - closedLoopF A C L * X * (closedLoopF A C L)ᵀ = 0 := by
      ext i j; have h1 := hK_mulVec L X (i, j)
      rw [show (fun b ↦ X b.1 b.2) = v from rfl, hv, Pi.zero_apply] at h1; exact h1.symm
    have hX0 : X = 0 := hF.transpose.steinLinearEquiv.injective (by
      simpa [Matrix.IsSchurStable.steinLinearEquiv_apply, Matrix.steinLinearMap_apply,
        Matrix.transpose_transpose] using hX)
    apply hv0; ext ⟨i, j⟩; exact congr_fun (congr_fun hX0 i) j
  have hrow : ∀ i : n, Continuous (fun M : Matrix n p ℝ ↦ M i) := fun i ↦ continuous_apply i
  have hM : ∀ i : n, ∀ j : p, Continuous (fun M : Matrix n p ℝ ↦ M i j) := fun i j ↦
    (continuous_apply j).comp (hrow i)
  have hK_cont : Continuous K := continuous_pi fun a ↦ continuous_pi fun b ↦
    continuous_const.sub ((continuous_closedLoopF_entry A C a.1 b.1).mul
      (continuous_closedLoopF_entry A C a.2 b.2))
  have hQ_entry : ∀ i j : n,
      Continuous (fun L : Matrix n p ℝ ↦ effectiveNoiseCov C Qw Rv L i j) := fun i j ↦ by
    simp only [effectiveNoiseCov_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    refine (continuous_finset_sum_add Finset.univ _ fun k _ ↦ Continuous.mul
      (continuous_finset_sum_add Finset.univ _ fun r _ ↦ Continuous.mul
        (continuous_const.sub (continuous_finset_sum_add Finset.univ _ fun s _ ↦
          (hM i s).mul continuous_const)) continuous_const)
      (continuous_const.sub (continuous_finset_sum_add Finset.univ _ fun s _ ↦
        (hM j s).mul continuous_const))).add
      (continuous_finset_sum_add Finset.univ _ fun k _ ↦ Continuous.mul
        (continuous_finset_sum_add Finset.univ _ fun r _ ↦
          (hM i r).mul continuous_const) (hM j k))
  let Pentry : Matrix n p ℝ → n → n → ℝ := fun L i j ↦
    ∑ b : n × n, (K L)⁻¹ (i, j) b * effectiveNoiseCov C Qw Rv L b.1 b.2
  have hP_cont : ∀ i j : n, ContinuousAt (fun L ↦ Pentry L i j) Lstar := fun i j ↦
    tendsto_finset_sum_add Finset.univ _ fun b _ ↦
      (hK_cont.continuousAt.matrix_inv_apply (hdet hLstar) (i, j) b).mul
        (hQ_entry b.1 b.2).continuousAt
  have hP_eq : ∀ {L : Matrix n p ℝ}, L ∈ stabilizingGains A C → ∀ i j : n,
      Pentry L i j = steadyStateErrorCov A C Qw Rv L i j := fun {L} hL i j ↦ by
    have hmul : K L *ᵥ (fun a ↦ steadyStateErrorCov A C Qw Rv L a.1 a.2) =
        fun a ↦ effectiveNoiseCov C Qw Rv L a.1 a.2 := by
      ext ⟨a, b⟩; rw [hK_mulVec]; nth_rw 1 [steadyStateErrorCov_eq Qw Rv hL]; simp
    have hinv : (K L)⁻¹ *ᵥ (fun a ↦ effectiveNoiseCov C Qw Rv L a.1 a.2) =
        fun a ↦ steadyStateErrorCov A C Qw Rv L a.1 a.2 := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet hL).isUnit,
        Matrix.one_mulVec]
    simpa [Pentry, Matrix.mulVec, dotProduct] using congr_fun hinv (i, j)
  have hP_tend : Tendsto (fun k ↦ steadyStateErrorCov A C Qw Rv (u k)) atTop
      (𝓝 (steadyStateErrorCov A C Qw Rv Lstar)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      rw [← hP_eq hLstar i j]
      exact ((hP_cont i j).tendsto.comp hu_lim).congr fun k ↦ hP_eq (hu k) i j
  let trP : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ (C * A * P * Aᵀ * Cᵀ).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul] }
  have htrP : Continuous trP := by dsimp [trP]; fun_prop
  simp_rw [innovLoss_eq_trace_add]
  exact ((htrP.continuousAt.tendsto.comp hP_tend).add tendsto_const_nhds).add tendsto_const_nhds

/-- **Sublevel-set compactness**: if
$(A, C A)$ is observable, $Q_w \succ 0$, and $R_v \succ 0$, then for every $L_0 \in
\mathbb{R}^{n \times p}$ the sublevel set
$\mathcal{L}_0 = \{ L \in \mathcal{S} \mid J_{\mathrm{innov}}(L) \le J_{\mathrm{innov}}(L_0) \}$
is compact. -/
theorem isCompact_sublevelSet {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    (L₀ : Matrix n p ℝ) :
    IsCompact (sublevelSet A C Qw Rv L₀) := by
  classical
  by_cases hn : Nonempty n
  · refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · rw [← isSeqClosed_iff_isClosed]; intro u Lstar hu_mem hu_lim
      have hu_stab : ∀ j, u j ∈ stabilizingGains A C := fun j ↦
        (mem_sublevelSet_iff.mp (hu_mem j)).1
      have hu_loss : ∀ j, innovLoss A C Qw Rv (u j) ≤ innovLoss A C Qw Rv L₀ := fun j ↦
        (mem_sublevelSet_iff.mp (hu_mem j)).2
      let P : Matrix n p ℝ → Polynomial ℂ := fun L ↦
        ((closedLoopF A C L).map Complex.ofRealHom).charpoly
      have hF_cont : Continuous fun L : Matrix n p ℝ ↦
          (closedLoopF A C L).map Complex.ofRealHom :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          Complex.continuous_ofReal.comp (continuous_closedLoopF_entry A C i j)
      have hnear : ∀ μ ∈ (P Lstar).roots, ∀ ε > 0,
          ∀ᶠ j in atTop, ∃ z ∈ (P (u j)).roots, ‖μ - z‖ < ε := fun μ hμ ε hε ↦
        (hu_lim.eventually (Polynomial.eventually_rel_roots_norm_sub_lt
          (fun k _ ↦ ((Matrix.continuous_charpoly_coeff k).comp hF_cont).continuousAt)
          (Eventually.of_forall fun L ↦ Matrix.charpoly_degree_eq_dim _) hε)).mono fun j hj ↦
            exists_mem_of_rel hj hμ
      have hspec_le : spectralRadius ℂ ((closedLoopF A C Lstar).map Complex.ofRealHom) ≤ 1 := by
        rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
        have hnorm_le : ‖μ‖ ≤ 1 := by
          by_contra hlt; push Not at hlt
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear μ
            ((mem_charpoly_roots_iff_mem_spectrum _ μ).mpr hμ) ((‖μ‖ - 1) / 2) (by linarith))
          obtain ⟨w, hw_root, hμw⟩ := hN N le_rfl
          have hw_lt : ‖w‖ < 1 := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp
            (mem_stabilizingGains_iff_isSchurStable.mp (hu_stab N)) w
            ((mem_charpoly_roots_iff_mem_spectrum _ w).mp hw_root)
          have htri : ‖μ‖ ≤ ‖μ - w‖ + ‖w‖ := by simpa using norm_add_le (μ - w) w
          linarith
        exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hnorm_le)
      have hLstar_stab : Lstar ∈ stabilizingGains A C := by
        rw [mem_stabilizingGains_iff]; refine lt_of_le_of_ne hspec_le fun hrad1 ↦ ?_
        obtain ⟨μ, w, hw1, hw_eig, hμ_rad⟩ :=
          exists_unit_eigenvector_spectralRadius (closedLoopF A C Lstar)
        have hw0 : w ≠ 0 := fun h0 ↦ by
          have : ‖WithLp.toLp 2 (0 : n → ℂ)‖ = 1 := h0 ▸ hw1; simp at this
        have hμ_root : μ ∈ (P Lstar).roots := (mem_charpoly_roots_iff_mem_spectrum _ μ).mpr
          (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hw_eig⟩)
        have hμ_norm : ‖μ‖ = 1 := by
          simpa using congrArg NNReal.toReal (ENNReal.coe_eq_one.mp (hμ_rad.trans hrad1))
        have hrad_toReal : Tendsto (fun j ↦ (spectralRadius ℂ
            ((closedLoopF A C (u j)).map Complex.ofRealHom)).toReal) atTop (𝓝 1) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear μ hμ_root ε hε)
          refine ⟨N, fun j hj ↦ ?_⟩; obtain ⟨z, hz_root, hμz⟩ := hN j hj
          have hrad_lt := mem_stabilizingGains_iff.mp (hu_stab j)
          have hz_le : ‖z‖ ≤ (spectralRadius ℂ
              ((closedLoopF A C (u j)).map Complex.ofRealHom)).toReal := by
            have hle : (‖z‖₊ : ℝ≥0∞) ≤
                spectralRadius ℂ ((closedLoopF A C (u j)).map Complex.ofRealHom) := by
              rw [spectralRadius_eq_of_unital]
              exact le_iSup_of_le z (le_iSup_of_le
                ((mem_charpoly_roots_iff_mem_spectrum _ z).mp hz_root) le_rfl)
            simpa using ENNReal.toReal_mono (lt_trans hrad_lt ENNReal.one_lt_top).ne hle
          have hrad_real_lt : (spectralRadius ℂ
              ((closedLoopF A C (u j)).map Complex.ofRealHom)).toReal < 1 :=
            (show (1 : ℝ≥0∞).toReal = 1 from rfl) ▸
              ENNReal.toReal_strict_mono ENNReal.one_ne_top hrad_lt
          have htri : ‖μ‖ ≤ ‖μ - z‖ + ‖z‖ := by simpa using norm_add_le (μ - z) z
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hrho1 : Tendsto (fun j ↦ spectralRadius ℂ
            ((closedLoopF A C (u j)).map Complex.ofRealHom)) atTop (𝓝 1) := by
          have heq : (fun j ↦ spectralRadius ℂ ((closedLoopF A C (u j)).map Complex.ofRealHom)) =
              fun j ↦ ENNReal.ofReal (spectralRadius ℂ
                ((closedLoopF A C (u j)).map Complex.ofRealHom)).toReal := funext fun j ↦
            (ENNReal.ofReal_toReal
              (lt_trans (mem_stabilizingGains_iff.mp (hu_stab j)) ENNReal.one_lt_top).ne).symm
          rw [heq, ← ENNReal.ofReal_one]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrad_toReal
        obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_innovLoss_atTop_of_isObservable_mul
          hobs hQw hRv hu_stab (Or.inl hrho1)).eventually_gt_atTop (innovLoss A C Qw Rv L₀))
        exact absurd (hj j le_rfl) (not_lt_of_ge (hu_loss j))
      exact mem_sublevelSet_iff.mpr ⟨hLstar_stab, le_of_tendsto
        (tendsto_innovLoss_of_tendsto A C Qw Rv hLstar_stab hu_stab hu_lim)
        (Eventually.of_forall hu_loss)⟩
    · rw [isBounded_iff_forall_norm_le]; by_contra hunbdd; push Not at hunbdd
      let Lseq : ℕ → Matrix n p ℝ := fun j ↦ Classical.choose (hunbdd (j : ℝ))
      have hmem : ∀ j, Lseq j ∈ stabilizingGains A C := fun j ↦
        (mem_sublevelSet_iff.mp (Classical.choose_spec (hunbdd (j : ℝ))).1).1
      have hloss : ∀ j, innovLoss A C Qw Rv (Lseq j) ≤ innovLoss A C Qw Rv L₀ := fun j ↦
        (mem_sublevelSet_iff.mp (Classical.choose_spec (hunbdd (j : ℝ))).1).2
      have hnorm : Tendsto (fun j ↦ ‖Lseq j‖) atTop atTop := tendsto_atTop_mono
        (fun j ↦ (Classical.choose_spec (hunbdd (j : ℝ))).2.le) tendsto_natCast_atTop_atTop
      obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_innovLoss_atTop_of_isObservable_mul
        hobs hQw hRv hmem (Or.inr hnorm)).eventually_gt_atTop (innovLoss A C Qw Rv L₀))
      exact absurd (hj j le_rfl) (not_lt_of_ge (hloss j))
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Set.subsingleton_of_subsingleton.isCompact

end InnovCoercivity

end Papers.arxiv_2507_14354
