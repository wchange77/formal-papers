module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph-Aware Diffusion Reranking (DIG-R) and Convergence

Formalizes Section 5.1 (Algorithm 2 `alg:dig-r`), Theorem A.1 (`thm:algo`), and the
Appendix A.6 convergence proposition of Hai Huang, *"Directed Information $\gamma$-covering:
An Information-Theoretic Framework for Context Engineering"* (`arXiv:2510.00079v1`):

- **Column normalization and damped propagation (`alg:dig-r`)**:
  `normalizeColumns` produces a column-stochastic transition matrix
  (`normalizeColumns_mem_colStochastic`),
  and `dampedPropagation` defines the affine update $r \mapsto \alpha r^{(0)} + (1-\alpha) P^\top r$
  with iterates `dampedPropagationIter` and single-step score `digRRerankScore`.
- **Complexity bounds (Theorem A.1 items 1–2)**:
  `digREdgeTokenCost` ($M^2 T$) and `digRPropCost` ($M K$, specializing to $M^2$ when $K = M$)
  with explicit upper bounds `digREdgeTokenCost_bound` and `digRPropCost_sparse_bound`.
- **Repaired $\ell^\infty$ contraction and geometric convergence (Theorem A.1 item 3 &
  Appendix A.6)**: for column-stochastic $P$ and $\alpha \in (0,1)$, $P^\top$ is row-stochastic
  and hence nonexpansive in $\ell^\infty$ (`norm_transpose_mulVec_le_lInf`). Consequently
  `dampedPropagationLInf` is a $(1-\alpha)$-contraction on `PiLp ⊤`
  (`contractingWith_dampedPropagationLInf`), admitting a unique fixed point
  (`existsUnique_fixedPoint_dampedPropagation`), geometric convergence at rate $(1-\alpha)^t$
  in $\ell^\infty$ (`dampedPropagation_lInf_rate`) and rate $M (1-\alpha)^t$ in $\ell^1$
  (`dampedPropagation_l1_rate_via_lInf`), explicit $O(\log(1/\varepsilon))$ iteration bounds
  (`dampedPropagation_lInf_le_eps`, `dampedPropagation_l1_le_eps`), and asymptotic limits.
- **$\ell^1$ contraction conditions and explicit counterexamples**:
  in contrast to the proof sketch in Appendix A.6, $P^\top$ need not be $\ell^1$-nonexpansive
  when $P$ is column-stochastic (`exists_counterexample_colStochastic_transpose_l1_expansion`),
  nor does the $(1-\alpha)$ one-step $\ell^1$-rate bound hold in general
  (`exists_counterexample_dampedPropagation_l1_rate`). However, `dampedPropagationL1` is a
  $(1-\alpha)$-contraction in $\ell^1$ whenever $P$ is row-stochastic
  (`contractingWith_dampedPropagationL1_of_rowStochastic`), and the non-transposed update
  $r \mapsto \alpha r^{(0)} + (1-\alpha) P r$ is a $(1-\alpha)$-contraction in $\ell^1$ when
  $P$ is column-stochastic (`norm_mulVec_le_l1_of_colStochastic`,
  `contractingWith_dampedMulVecL1_of_colStochastic`).
-/

public section

noncomputable section

open scoped BigOperators NNReal
open Matrix WithLp Filter Topology

namespace Papers.arxiv_2510_00079

/-! ### 1. Algorithm 2 (DIG-R) and Complexity Bounds -/

section AlgorithmDefs

/-- Column-stochastic normalization of an `M × M` edge-weight matrix `W`. Zero-sum columns are
mapped to the uniform column `(M : ℝ)⁻¹`. -/
def normalizeColumns {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    let colSum := ∑ i' : Fin M, W i' j
    if colSum = 0 then (M : ℝ)⁻¹ else W i j / colSum

/-- Definitional unfolding of `normalizeColumns`. -/
theorem normalizeColumns_def {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) :
    normalizeColumns W =
      Matrix.of fun i j ↦
        if ∑ i' : Fin M, W i' j = 0 then (M : ℝ)⁻¹ else W i j / ∑ i' : Fin M, W i' j := by
  rfl

/-- Entrywise evaluation of `normalizeColumns`. -/
theorem normalizeColumns_apply {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) :
    normalizeColumns W i j =
      if ∑ i' : Fin M, W i' j = 0 then (M : ℝ)⁻¹ else W i j / ∑ i' : Fin M, W i' j := by
  rfl

/-- Column normalization preserves entrywise nonnegativity. -/
theorem normalizeColumns_nonneg {M : ℕ} {W : Matrix (Fin M) (Fin M) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (i j : Fin M) : 0 ≤ normalizeColumns W i j := by
  by_cases h : ∑ i' : Fin M, W i' j = 0
  · simp [normalizeColumns_apply, h]
  · simp only [normalizeColumns_apply, h, ↓reduceIte]
    exact div_nonneg (hW i j) (Finset.sum_nonneg fun i' _ ↦ hW i' j)

/-- If `M > 0` and `W` has nonnegative entries, then `normalizeColumns W` is column-stochastic. -/
theorem normalizeColumns_mem_colStochastic {M : ℕ} [NeZero M] {W : Matrix (Fin M) (Fin M) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) : normalizeColumns W ∈ Matrix.colStochastic ℝ (Fin M) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨normalizeColumns_nonneg hW, fun j ↦ ?_⟩
  by_cases h : ∑ i' : Fin M, W i' j = 0
  · simp only [normalizeColumns_apply, h, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne M))
  · simp only [normalizeColumns_apply, h, ↓reduceIte, ← Finset.sum_div, div_self h]

/-- Single damped propagation operator $F(r) = \alpha r^{(0)} + (1 - \alpha) P^\top r$
on $\mathbb{R}^M$. -/
def dampedPropagation {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (r : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ α * r0 i + (1 - α) * (Pᵀ *ᵥ r) i

/-- Definitional unfolding of `dampedPropagation`. -/
theorem dampedPropagation_def {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (r : Fin M → ℝ) :
    dampedPropagation P r0 α r = fun i ↦ α * r0 i + (1 - α) * (Pᵀ *ᵥ r) i := by
  rfl

/-- Coordinatewise evaluation of `dampedPropagation`. -/
theorem dampedPropagation_apply {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (r : Fin M → ℝ) (i : Fin M) :
    dampedPropagation P r0 α r i = α * r0 i + (1 - α) * (Pᵀ *ᵥ r) i := by
  rfl

/-- Damped propagation lifted to the $\ell^\infty$ space `PiLp ⊤ (fun _ : Fin M ↦ ℝ)`. -/
def dampedPropagationLInf {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (r : PiLp ⊤ (fun _ : Fin M ↦ ℝ)) : PiLp ⊤ (fun _ : Fin M ↦ ℝ) :=
  WithLp.toLp ⊤ (dampedPropagation P r0 α (WithLp.ofLp r))

/-- Definitional unfolding of `dampedPropagationLInf`. -/
theorem dampedPropagationLInf_def {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (r : PiLp ⊤ (fun _ : Fin M ↦ ℝ)) :
    dampedPropagationLInf P r0 α r =
      WithLp.toLp ⊤ (dampedPropagation P r0 α (WithLp.ofLp r)) := by
  rfl

/-- Underlying function of `dampedPropagationLInf`. -/
@[simp]
theorem ofLp_dampedPropagationLInf {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (r : PiLp ⊤ (fun _ : Fin M ↦ ℝ)) :
    WithLp.ofLp (dampedPropagationLInf P r0 α r) =
      dampedPropagation P r0 α (WithLp.ofLp r) := by
  rfl

/-- Damped propagation lifted to the $\ell^1$ space `PiLp 1 (fun _ : Fin M ↦ ℝ)`. -/
def dampedPropagationL1 {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (r : PiLp 1 (fun _ : Fin M ↦ ℝ)) : PiLp 1 (fun _ : Fin M ↦ ℝ) :=
  WithLp.toLp 1 (dampedPropagation P r0 α (WithLp.ofLp r))

/-- Definitional unfolding of `dampedPropagationL1`. -/
theorem dampedPropagationL1_def {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (r : PiLp 1 (fun _ : Fin M ↦ ℝ)) :
    dampedPropagationL1 P r0 α r =
      WithLp.toLp 1 (dampedPropagation P r0 α (WithLp.ofLp r)) := by
  rfl

/-- Underlying function of `dampedPropagationL1`. -/
@[simp]
theorem ofLp_dampedPropagationL1 {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (r : PiLp 1 (fun _ : Fin M ↦ ℝ)) :
    WithLp.ofLp (dampedPropagationL1 P r0 α r) =
      dampedPropagation P r0 α (WithLp.ofLp r) := by
  rfl

/-- The `t`-step iterate $r^{(t)} = F^t(r^{(0)})$ of damped propagation. -/
def dampedPropagationIter {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ)
    (t : ℕ) : Fin M → ℝ :=
  (dampedPropagation P r0 α)^[t] r0

/-- Definitional unfolding of `dampedPropagationIter`. -/
theorem dampedPropagationIter_def {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (t : ℕ) :
    dampedPropagationIter P r0 α t = (dampedPropagation P r0 α)^[t] r0 := by
  rfl

/-- Base step $r^{(0)} = r^{(0)}$ of `dampedPropagationIter`. -/
@[simp]
theorem dampedPropagationIter_zero {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) : dampedPropagationIter P r0 α 0 = r0 := by
  rfl

/-- Recurrence $r^{(t+1)} = F(r^{(t)})$ of `dampedPropagationIter`. -/
@[simp]
theorem dampedPropagationIter_succ {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ)
    (α : ℝ) (t : ℕ) :
    dampedPropagationIter P r0 α (t + 1) =
      dampedPropagation P r0 α (dampedPropagationIter P r0 α t) := by
  exact Function.iterate_succ_apply' (dampedPropagation P r0 α) t r0

/-- Lifting `dampedPropagationIter` to `PiLp ⊤` commutes with iteration. -/
theorem iterate_dampedPropagationLInf_toLp {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ)
    (r0 : Fin M → ℝ) (α : ℝ) (t : ℕ) :
    (dampedPropagationLInf P r0 α)^[t] (WithLp.toLp ⊤ r0) =
      WithLp.toLp ⊤ (dampedPropagationIter P r0 α t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, dampedPropagationIter_succ, dampedPropagationLInf_def]

/-- Lifting `dampedPropagationIter` to `PiLp 1` commutes with iteration. -/
theorem iterate_dampedPropagationL1_toLp {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ)
    (r0 : Fin M → ℝ) (α : ℝ) (t : ℕ) :
    (dampedPropagationL1 P r0 α)^[t] (WithLp.toLp 1 r0) =
      WithLp.toLp 1 (dampedPropagationIter P r0 α t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, dampedPropagationIter_succ, dampedPropagationL1_def]

/-- Single-step DIG-R reranking score $r^{(1)} = \alpha r^{(0)} + (1 - \alpha) P^\top r^{(0)}$. -/
def digRRerankScore {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ) :
    Fin M → ℝ :=
  dampedPropagationIter P r0 α 1

/-- Definitional unfolding of `digRRerankScore`. -/
theorem digRRerankScore_def {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (r0 : Fin M → ℝ) (α : ℝ) :
    digRRerankScore P r0 α = dampedPropagation P r0 α r0 := by
  rfl

/-- Pairwise edge-matrix forward token budget $M^2 T$ for `M` candidate chunks of length `≤ T`. -/
def digREdgeTokenCost (M T : ℕ) : ℕ := M ^ 2 * T

/-- Definitional unfolding of `digREdgeTokenCost`. -/
theorem digREdgeTokenCost_def (M T : ℕ) : digREdgeTokenCost M T = M ^ 2 * T := by rfl

/-- Per-iteration propagation operation budget $M K$ for sparse $K$-neighbor graphs. -/
def digRPropCost (M K : ℕ) : ℕ := M * K

/-- Definitional unfolding of `digRPropCost`. -/
theorem digRPropCost_def (M K : ℕ) : digRPropCost M K = M * K := by rfl

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 2):
Dense propagation cost (`K = M`) equals $M^2$. -/
theorem digRPropCost_dense (M : ℕ) : digRPropCost M M = M ^ 2 := by
  rw [digRPropCost_def, sq]

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 1):
Pairwise forward-token count over all `(i, j) : Fin M × Fin M` with chunk lengths `len j ≤ T`
is bounded above by `digREdgeTokenCost M T = M^2 * T`. -/
theorem digREdgeTokenCost_bound {M T : ℕ} {len : Fin M → ℕ} (hlen : ∀ j, len j ≤ T) :
    ∑ _i : Fin M, ∑ j : Fin M, len j ≤ digREdgeTokenCost M T := by
  calc
    ∑ _i : Fin M, ∑ j : Fin M, len j
        ≤ ∑ _i : Fin M, ∑ _j : Fin M, T := by
          gcongr with i _ j _; exact hlen j
    _ = digREdgeTokenCost M T := by
          simp [digREdgeTokenCost_def, sq, mul_assoc]

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 2):
Sparse propagation edge count over neighborhoods `nbrs j` of size `≤ K` is bounded above by
`digRPropCost M K = M * K`. -/
theorem digRPropCost_sparse_bound {M K : ℕ} {nbrs : Fin M → Finset (Fin M)}
    (hnbrs : ∀ j, (nbrs j).card ≤ K) :
    ∑ j : Fin M, (nbrs j).card ≤ digRPropCost M K := by
  calc
    ∑ j : Fin M, (nbrs j).card ≤ ∑ _j : Fin M, K := by gcongr with j _; exact hnbrs j
    _ = digRPropCost M K := by simp [digRPropCost_def]

end AlgorithmDefs

/-! ### 2. Repaired `ℓ^∞` Contraction, Unique Fixed Point, and Geometric Rates -/

section LInfConvergence

/-- Any row-stochastic matrix is nonexpansive in `ℓ^∞` (`PiLp ⊤`). -/
theorem norm_mulVec_le_lInf_of_rowStochastic {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin M)) (v : Fin M → ℝ) :
    ‖WithLp.toLp ⊤ (Q *ᵥ v)‖ ≤ ‖WithLp.toLp ⊤ v‖ := by
  rw [PiLp.norm_toLp, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  calc
    ‖(Q *ᵥ v) i‖ = |∑ j : Fin M, Q i j * v j| := by
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin M, |Q i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, Q i j * |v j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
    _ ≤ ∑ j : Fin M, Q i j * ‖v‖ := by
      gcongr with j _
      · exact Matrix.nonneg_of_mem_rowStochastic hQ
      · rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm v j
    _ = (∑ j : Fin M, Q i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖v‖ := by rw [Matrix.sum_row_of_mem_rowStochastic hQ i, one_mul]

/-- If `P` is column-stochastic, then `Pᵀ` is row-stochastic and hence nonexpansive in `ℓ^∞`. -/
theorem norm_transpose_mulVec_le_lInf {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) (v : Fin M → ℝ) :
    ‖WithLp.toLp ⊤ (Pᵀ *ᵥ v)‖ ≤ ‖WithLp.toLp ⊤ v‖ :=
  norm_mulVec_le_lInf_of_rowStochastic
    (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.2 hP) v

private theorem dampedPropagation_sub_eq {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ)
    (r0 : Fin M → ℝ) (α : ℝ) (r u : Fin M → ℝ) :
    dampedPropagation P r0 α r - dampedPropagation P r0 α u =
      (1 - α) • (Pᵀ *ᵥ (r - u)) := by
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dampedPropagation_apply,
    Matrix.mulVec_sub]
  ring

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 3) and
**Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
For column-stochastic `P` and `α ∈ (0, 1)`, `dampedPropagationLInf P r0 α` is a
`(1 - α)`-contraction on `PiLp ⊤` (repaired $\ell^\infty$ formulation). -/
theorem contractingWith_dampedPropagationLInf {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) (r0 : Fin M → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ContractingWith ⟨1 - α, by linarith⟩ (dampedPropagationLInf P r0 α) := by
  refine ⟨by exact_mod_cast (by linarith : 1 - α < 1), LipschitzWith.of_dist_le_mul fun r u ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : dampedPropagationLInf P r0 α r - dampedPropagationLInf P r0 α u =
      (1 - α) • WithLp.toLp ⊤ (Pᵀ *ᵥ (WithLp.ofLp r - WithLp.ofLp u)) := by
    ext i
    have hi := congr_fun (dampedPropagation_sub_eq P r0 α (WithLp.ofLp r) (WithLp.ofLp u)) i
    simpa [dampedPropagationLInf_def] using hi
  rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
  calc
    (1 - α) * ‖WithLp.toLp ⊤ (Pᵀ *ᵥ (WithLp.ofLp r - WithLp.ofLp u))‖
        ≤ (1 - α) * ‖WithLp.toLp ⊤ (WithLp.ofLp r - WithLp.ofLp u)‖ :=
          mul_le_mul_of_nonneg_left (norm_transpose_mulVec_le_lInf hP _) (by linarith)
    _ = ((⟨1 - α, by linarith⟩ : ℝ≥0) : ℝ) * ‖r - u‖ := rfl

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 3) and
**Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Banach fixed-point existence and uniqueness for `dampedPropagation`. -/
theorem existsUnique_fixedPoint_dampedPropagation {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) (r0 : Fin M → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! rStar, dampedPropagation P r0 α rStar = rStar := by
  have hf := contractingWith_dampedPropagationLInf hP r0 hα0 hα1
  refine ⟨WithLp.ofLp (hf.fixedPoint (dampedPropagationLInf P r0 α)), ?_, ?_⟩
  · have hfix := congr_arg WithLp.ofLp hf.fixedPoint_isFixedPt
    simpa [dampedPropagationLInf_def] using hfix
  · intro r' hr'
    have hfix' : Function.IsFixedPt (dampedPropagationLInf P r0 α) (WithLp.toLp ⊤ r') := by
      ext i
      simpa [dampedPropagationLInf_def] using congr_fun hr' i
    exact congr_arg WithLp.ofLp (hf.fixedPoint_unique hfix')

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Exact geometric convergence rate $(1 - \alpha)^t$ of `dampedPropagationIter`
in $\ell^\infty$. -/
theorem dampedPropagation_lInf_rate {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar) (t : ℕ) :
    ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α t - rStar)‖ ≤
      (1 - α) ^ t * ‖WithLp.toLp ⊤ (r0 - rStar)‖ := by
  have hf := contractingWith_dampedPropagationLInf hP r0 hα0 hα1
  have hfix : dampedPropagationLInf P r0 α (WithLp.toLp ⊤ rStar) = WithLp.toLp ⊤ rStar := by
    ext i
    simpa [dampedPropagationLInf_def] using congr_fun hrStar i
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep :
        WithLp.toLp ⊤ (dampedPropagationIter P r0 α (t + 1) - rStar) =
          dampedPropagationLInf P r0 α (WithLp.toLp ⊤ (dampedPropagationIter P r0 α t)) -
            dampedPropagationLInf P r0 α (WithLp.toLp ⊤ rStar) := by
      rw [hfix, dampedPropagationIter_succ]
      rfl
    have hdist :
        dist (dampedPropagationLInf P r0 α (WithLp.toLp ⊤ (dampedPropagationIter P r0 α t)))
            (dampedPropagationLInf P r0 α (WithLp.toLp ⊤ rStar)) ≤
          (1 - α) * dist (WithLp.toLp ⊤ (dampedPropagationIter P r0 α t))
            (WithLp.toLp ⊤ rStar) :=
      hf.dist_le_mul _ _
    rw [dist_eq_norm, dist_eq_norm, ← hstep] at hdist
    calc
      ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α (t + 1) - rStar)‖
          ≤ (1 - α) * ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α t - rStar)‖ := hdist
      _ ≤ (1 - α) * ((1 - α) ^ t * ‖WithLp.toLp ⊤ (r0 - rStar)‖) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - α) ^ (t + 1) * ‖WithLp.toLp ⊤ (r0 - rStar)‖ := by
          rw [pow_succ', mul_assoc]

/-- On `Fin M → ℝ`, the $\ell^1$ norm is bounded by `M` times the $\ell^\infty$ norm. -/
theorem norm_l1_le_mul_norm_lInf {M : ℕ} (v : Fin M → ℝ) :
    ‖WithLp.toLp 1 v‖ ≤ (M : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
  rw [PiLp.norm_eq_of_L1]
  calc
    ∑ i : Fin M, ‖(WithLp.toLp 1 v) i‖
        ≤ ∑ _i : Fin M, ‖WithLp.toLp ⊤ v‖ := by
          gcongr with i _
          exact PiLp.norm_apply_le (WithLp.toLp ⊤ v) i
    _ = (M : ℝ) * ‖WithLp.toLp ⊤ v‖ := by simp

/-- On `Fin M → ℝ`, the $\ell^\infty$ norm is bounded by the $\ell^1$ norm. -/
theorem norm_lInf_le_norm_l1 {M : ℕ} (v : Fin M → ℝ) :
    ‖WithLp.toLp ⊤ v‖ ≤ ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 1 v))]
  intro i
  rw [PiLp.norm_eq_of_L1]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg ((WithLp.toLp 1 v) j)) (Finset.mem_univ i)

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Geometric convergence rate in $\ell^1$ deduced from the $\ell^\infty$ contraction, carrying an
explicit dimension factor `M`. -/
theorem dampedPropagation_l1_rate_via_lInf {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar) (t : ℕ) :
    ‖WithLp.toLp 1 (dampedPropagationIter P r0 α t - rStar)‖ ≤
      (M : ℝ) * (1 - α) ^ t * ‖WithLp.toLp 1 (r0 - rStar)‖ := by
  calc
    ‖WithLp.toLp 1 (dampedPropagationIter P r0 α t - rStar)‖
        ≤ (M : ℝ) * ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α t - rStar)‖ :=
          norm_l1_le_mul_norm_lInf _
    _ ≤ (M : ℝ) * ((1 - α) ^ t * ‖WithLp.toLp ⊤ (r0 - rStar)‖) :=
          mul_le_mul_of_nonneg_left (dampedPropagation_lInf_rate hP hα0 hα1 hrStar t)
            (Nat.cast_nonneg M)
    _ ≤ (M : ℝ) * ((1 - α) ^ t * ‖WithLp.toLp 1 (r0 - rStar)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_lInf_le_norm_l1 _) (pow_nonneg (by linarith) t))
            (Nat.cast_nonneg M)
    _ = (M : ℝ) * (1 - α) ^ t * ‖WithLp.toLp 1 (r0 - rStar)‖ := by ring

private theorem geom_mul_le_of_ceil_log_le {q d₀ ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd₀ : 0 ≤ d₀) (hε : 0 < ε) {t : ℕ}
    (ht : Nat.ceil (Real.log (d₀ / ε) / Real.log (1 / q)) ≤ t) :
    q ^ t * d₀ ≤ ε := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd₀_pos
  · simpa using hε.le
  · have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos (one_lt_one_div hq0 hq1)
    have hratio : Real.log (d₀ / ε) / Real.log (1 / q) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ht)
    have hlog_le : Real.log (d₀ / ε) ≤ Real.log ((1 / q) ^ t) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_pos).1 hratio
    have hpow_le : d₀ / ε ≤ (1 / q) ^ t :=
      (Real.log_le_log_iff (div_pos hd₀_pos hε) (pow_pos (one_div_pos.2 hq0) t)).1 hlog_le
    rw [_root_.one_div_pow, div_le_iff₀ hε] at hpow_le
    have hqt_ne : q ^ t ≠ 0 := (pow_pos hq0 t).ne'
    calc
      q ^ t * d₀ ≤ q ^ t * (1 / q ^ t * ε) :=
        mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hq0.le t)
      _ = ε := by field_simp

/-- **Theorem A.1 (`thm:algo`, `main.tex` L638–646)** (item 3) and
**Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Explicit $O(\log(1/\varepsilon))$ iteration bound in $\ell^\infty$ (`PiLp ⊤`). -/
theorem dampedPropagation_lInf_le_eps {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar)
    (hε : 0 < ε) {t : ℕ}
    (ht : Nat.ceil (Real.log (‖WithLp.toLp ⊤ (r0 - rStar)‖ / ε) / Real.log (1 / (1 - α))) ≤ t) :
    dist (WithLp.toLp ⊤ (dampedPropagationIter P r0 α t)) (WithLp.toLp ⊤ rStar) ≤ ε := by
  rw [dist_eq_norm]
  calc
    ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α t) - WithLp.toLp ⊤ rStar‖
        = ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 α t - rStar)‖ := rfl
    _ ≤ (1 - α) ^ t * ‖WithLp.toLp ⊤ (r0 - rStar)‖ :=
          dampedPropagation_lInf_rate hP hα0 hα1 hrStar t
    _ ≤ ε :=
          geom_mul_le_of_ceil_log_le (by linarith) (by linarith) (norm_nonneg _) hε ht

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Explicit $O(\log(1/\varepsilon))$ iteration bound in $\ell^1$ (`PiLp 1`). -/
theorem dampedPropagation_l1_le_eps {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar)
    (hε : 0 < ε) {t : ℕ}
    (ht : Nat.ceil (Real.log (((M : ℝ) * ‖WithLp.toLp 1 (r0 - rStar)‖) / ε) /
      Real.log (1 / (1 - α))) ≤ t) :
    dist (WithLp.toLp 1 (dampedPropagationIter P r0 α t)) (WithLp.toLp 1 rStar) ≤ ε := by
  rw [dist_eq_norm]
  calc
    ‖WithLp.toLp 1 (dampedPropagationIter P r0 α t) - WithLp.toLp 1 rStar‖
        = ‖WithLp.toLp 1 (dampedPropagationIter P r0 α t - rStar)‖ := rfl
    _ ≤ (1 - α) ^ t * ((M : ℝ) * ‖WithLp.toLp 1 (r0 - rStar)‖) := by
          have h := dampedPropagation_l1_rate_via_lInf hP hα0 hα1 hrStar t
          linarith
    _ ≤ ε :=
          geom_mul_le_of_ceil_log_le (by linarith) (by linarith) (by positivity) hε ht

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Convergence of `dampedPropagationIter` to the fixed point in `PiLp ⊤`. -/
theorem tendsto_dampedPropagationLInf {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar) :
    Tendsto (fun t ↦ WithLp.toLp ⊤ (dampedPropagationIter P r0 α t))
      atTop (𝓝 (WithLp.toLp ⊤ rStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (Real.log (‖WithLp.toLp ⊤ (r0 - rStar)‖ / (ε / 2)) /
    Real.log (1 / (1 - α))), fun t ht ↦ ?_⟩
  exact (dampedPropagation_lInf_le_eps hP hα0 hα1 hrStar (half_pos hε) ht).trans_lt
    (half_lt_self hε)

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Convergence of `dampedPropagationIter` to the fixed point in `PiLp 1`. -/
theorem tendsto_dampedPropagationL1 {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar) :
    Tendsto (fun t ↦ WithLp.toLp 1 (dampedPropagationIter P r0 α t))
      atTop (𝓝 (WithLp.toLp 1 rStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (Real.log (((M : ℝ) * ‖WithLp.toLp 1 (r0 - rStar)‖) / (ε / 2)) /
    Real.log (1 / (1 - α))), fun t ht ↦ ?_⟩
  exact (dampedPropagation_l1_le_eps hP hα0 hα1 hrStar (half_pos hε) ht).trans_lt
    (half_lt_self hε)

/-- **Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**:
Convergence of `dampedPropagationIter` to `rStar` in the product topology on `Fin M → ℝ`. -/
theorem tendsto_dampedPropagationIter {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) {r0 rStar : Fin M → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hrStar : dampedPropagation P r0 α rStar = rStar) :
    Tendsto (dampedPropagationIter P r0 α) atTop (𝓝 rStar) :=
  (PiLp.continuous_ofLp ⊤ (fun _ : Fin M ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_dampedPropagationLInf hP hα0 hα1 hrStar)

end LInfConvergence

/-! ### 3. `ℓ¹` Contraction Conditions and Explicit Counterexamples -/

section L1AndCounterexamples

/-- Any column-stochastic matrix is nonexpansive in `ℓ¹` (`PiLp 1`) under left-multiplication
$v \mapsto Q v$. -/
theorem norm_mulVec_le_l1_of_colStochastic {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : Q ∈ Matrix.colStochastic ℝ (Fin M)) (v : Fin M → ℝ) :
    ‖WithLp.toLp 1 (Q *ᵥ v)‖ ≤ ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  calc
    ∑ i : Fin M, ‖(Q *ᵥ v) i‖
        = ∑ i : Fin M, |∑ j : Fin M, Q i j * v j| := by
          simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin M, ∑ j : Fin M, |Q i j * v j| := by
          gcongr with i _; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin M, ∑ j : Fin M, Q i j * |v j| := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hQ)]
    _ = ∑ j : Fin M, (∑ i : Fin M, Q i j) * |v j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin M, ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.sum_col_of_mem_colStochastic hQ j, one_mul, Real.norm_eq_abs]

/-- If `P` is row-stochastic, then `Pᵀ` is column-stochastic and hence nonexpansive in `ℓ¹`. -/
theorem norm_transpose_mulVec_le_l1_of_rowStochastic {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin M)) (v : Fin M → ℝ) :
    ‖WithLp.toLp 1 (Pᵀ *ᵥ v)‖ ≤ ‖WithLp.toLp 1 v‖ :=
  norm_mulVec_le_l1_of_colStochastic
    (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.2 hP) v

/-- If `P` is row-stochastic and `α ∈ (0, 1)`, then `dampedPropagationL1 P r0 α` is a
`(1 - α)`-contraction in `PiLp 1`. -/
theorem contractingWith_dampedPropagationL1_of_rowStochastic {M : ℕ}
    {P : Matrix (Fin M) (Fin M) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin M)) (r0 : Fin M → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContractingWith ⟨1 - α, by linarith⟩ (dampedPropagationL1 P r0 α) := by
  refine ⟨by exact_mod_cast (by linarith : 1 - α < 1), LipschitzWith.of_dist_le_mul fun r u ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : dampedPropagationL1 P r0 α r - dampedPropagationL1 P r0 α u =
      (1 - α) • WithLp.toLp 1 (Pᵀ *ᵥ (WithLp.ofLp r - WithLp.ofLp u)) := by
    ext i
    have hi := congr_fun (dampedPropagation_sub_eq P r0 α (WithLp.ofLp r) (WithLp.ofLp u)) i
    simpa [dampedPropagationL1_def] using hi
  rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
  calc
    (1 - α) * ‖WithLp.toLp 1 (Pᵀ *ᵥ (WithLp.ofLp r - WithLp.ofLp u))‖
        ≤ (1 - α) * ‖WithLp.toLp 1 (WithLp.ofLp r - WithLp.ofLp u)‖ :=
          mul_le_mul_of_nonneg_left (norm_transpose_mulVec_le_l1_of_rowStochastic hP _)
            (by linarith)
    _ = ((⟨1 - α, by linarith⟩ : ℝ≥0) : ℝ) * ‖r - u‖ := rfl

/-- If `P` is column-stochastic and `α ∈ (0, 1)`, the non-transposed damped update
$r \mapsto \alpha r^{(0)} + (1 - \alpha) P r$ is a `(1 - α)`-contraction in `PiLp 1`. -/
theorem contractingWith_dampedMulVecL1_of_colStochastic {M : ℕ}
    {P : Matrix (Fin M) (Fin M) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin M)) (r0 : Fin M → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContractingWith ⟨1 - α, by linarith⟩
      (fun r : PiLp 1 (fun _ : Fin M ↦ ℝ) ↦
        WithLp.toLp 1 (fun i ↦ α * r0 i + (1 - α) * (P *ᵥ WithLp.ofLp r) i)) := by
  have hPt : Pᵀ ∈ Matrix.rowStochastic ℝ (Fin M) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.2 hP
  have hfn :
      (fun r : PiLp 1 (fun _ : Fin M ↦ ℝ) ↦
        WithLp.toLp 1 (fun i ↦ α * r0 i + (1 - α) * (P *ᵥ WithLp.ofLp r) i)) =
        dampedPropagationL1 Pᵀ r0 α := by
    ext r i
    simp [dampedPropagationL1_def, dampedPropagation_def]
  rw [hfn]
  exact contractingWith_dampedPropagationL1_of_rowStochastic hPt r0 hα0 hα1

/-- **Counterexample to $\ell^1$ nonexpansiveness of $P^\top$** in
**Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**; see
`Papers/arxiv_2510_00079/README.md` (`## Formalization Notes`).
For the $2 \times 2$ column-stochastic matrix $P = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$
and $v = (1, 0)$, $\|P^\top v\|_1 = 2 > 1 = \|v\|_1$. Moreover, with $\alpha = 1/4$,
$r = (1, 0)$, and $u = (0, 0)$, `dampedPropagationL1` expands $\ell^1$ distance from $1$ to $3/2$
for every initial vector $r^{(0)}$. -/
theorem exists_counterexample_colStochastic_transpose_l1_expansion :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v r u : Fin 2 → ℝ) (α : ℝ),
      P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      0 < α ∧ α < 1 ∧
      ‖WithLp.toLp 1 (Pᵀ *ᵥ v)‖ = 2 ∧
      ‖WithLp.toLp 1 v‖ = 1 ∧
      ‖WithLp.toLp 1 v‖ < ‖WithLp.toLp 1 (Pᵀ *ᵥ v)‖ ∧
      ∀ r0 : Fin 2 → ℝ,
        dist (dampedPropagationL1 P r0 α (WithLp.toLp 1 r))
          (dampedPropagationL1 P r0 α (WithLp.toLp 1 u)) = 3 / 2 ∧
        dist (WithLp.toLp 1 r) (WithLp.toLp 1 u) = 1 ∧
        dist (WithLp.toLp 1 r) (WithLp.toLp 1 u) <
          dist (dampedPropagationL1 P r0 α (WithLp.toLp 1 r))
            (dampedPropagationL1 P r0 α (WithLp.toLp 1 u)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let v : Fin 2 → ℝ := ![1, 0]
  let u : Fin 2 → ℝ := ![0, 0]
  have hP : P ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [P]
    · intro j; fin_cases j <;> simp [P, Fin.sum_univ_two]
  have hPv : ‖WithLp.toLp 1 (Pᵀ *ᵥ v)‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [P, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hv : ‖WithLp.toLp 1 v‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [v]
  refine ⟨P, v, v, u, 1 / 4, hP, by norm_num, by norm_num, hPv, hv, by linarith, fun r0 ↦ ?_⟩
  have hdist1 :
      dist (dampedPropagationL1 P r0 (1 / 4) (WithLp.toLp 1 v))
        (dampedPropagationL1 P r0 (1 / 4) (WithLp.toLp 1 u)) = 3 / 2 := by
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp [dampedPropagationL1_def, dampedPropagation_def, P, v, u, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hdist0 : dist (WithLp.toLp 1 v) (WithLp.toLp 1 u) = 1 := by
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp [v, u]
  exact ⟨hdist1, hdist0, by linarith⟩

/-- **Counterexample to the unscaled $(1-\alpha)^t$ $\ell^1$ convergence rate** in
**Appendix A.6 Proposition (`sec:proof-algorithm`, `main.tex` L648–680)**; see
`Papers/arxiv_2510_00079/README.md` (`## Formalization Notes`).
For the $4 \times 4$ column-stochastic matrix with first row $(0, 1, 1, 1)$, second row
$(1, 0, 0, 0)$, and zero third and fourth rows,
$r^{(0)} = (0, 1, 0, 0)$, $\alpha = 1/4$, and fixed point $r^\star = (3/7, 4/7, 9/28, 9/28)$,
the one-step $\ell^1$ error satisfies
$(1 - \alpha) \|r^{(0)} - r^\star\|_1 = 9/8 < 9/7 = \|r^{(1)} - r^\star\|_1$. -/
theorem exists_counterexample_dampedPropagation_l1_rate :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (r0 rStar : Fin 4 → ℝ) (α : ℝ),
      P ∈ Matrix.colStochastic ℝ (Fin 4) ∧
      0 < α ∧ α < 1 ∧
      dampedPropagation P r0 α rStar = rStar ∧
      (1 - α) * ‖WithLp.toLp 1 (r0 - rStar)‖ <
        ‖WithLp.toLp 1 (dampedPropagationIter P r0 α 1 - rStar)‖ := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 1, 1], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let r0 : Fin 4 → ℝ := ![0, 1, 0, 0]
  let rStar : Fin 4 → ℝ := ![3 / 7, 4 / 7, 9 / 28, 9 / 28]
  have hP : P ∈ Matrix.colStochastic ℝ (Fin 4) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [P]
    · intro j; fin_cases j <;> simp [P, Fin.sum_univ_four]
  have hfix : dampedPropagation P r0 (1 / 4) rStar = rStar := by
    ext i
    fin_cases i <;>
      simp [dampedPropagation_apply, P, r0, rStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hlhs : (1 - 1 / 4 : ℝ) * ‖WithLp.toLp 1 (r0 - rStar)‖ = 9 / 8 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_four]
    simp [r0, rStar]
    norm_num
  have hrhs : ‖WithLp.toLp 1 (dampedPropagationIter P r0 (1 / 4) 1 - rStar)‖ = 9 / 7 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_four]
    simp [dampedPropagationIter_succ, dampedPropagationIter_zero, dampedPropagation_apply,
      P, r0, rStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num
  refine ⟨P, r0, rStar, 1 / 4, hP, by norm_num, by norm_num, hfix, ?_⟩
  linarith

end L1AndCounterexamples

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity of column normalization, `ℓ^∞` contraction, fixed-point uniqueness, and
geometric convergence on a $2 \times 2$ positive weight matrix. -/
theorem exists_nontrivial_digR_convergence :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![1, 1]]
    let P := normalizeColumns W
    let r0 : Fin 2 → ℝ := ![1, 0]
    P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
    (∃! rStar, dampedPropagation P r0 (1 / 2) rStar = rStar) ∧
    ∀ rStar, dampedPropagation P r0 (1 / 2) rStar = rStar →
      ∀ t : ℕ, ‖WithLp.toLp ⊤ (dampedPropagationIter P r0 (1 / 2) t - rStar)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp ⊤ (r0 - rStar)‖ := by
  intro W P r0
  have hW : ∀ i j : Fin 2, 0 ≤ W i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hP : P ∈ Matrix.colStochastic ℝ (Fin 2) := normalizeColumns_mem_colStochastic hW
  refine ⟨hP, existsUnique_fixedPoint_dampedPropagation hP r0 (by norm_num) (by norm_num),
    fun rStar hrStar t ↦ ?_⟩
  have hrate := dampedPropagation_lInf_rate hP (by norm_num) (by norm_num) hrStar t
  norm_num at hrate ⊢
  exact hrate

end NonVacuity

end Papers.arxiv_2510_00079
