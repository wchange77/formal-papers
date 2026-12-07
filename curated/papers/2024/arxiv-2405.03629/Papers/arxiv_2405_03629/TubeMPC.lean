module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Configuration-Constrained Tube Model Predictive Control Foundations

Formalization of Sections 1 and 2.1–2.3 ("Tube Model Predictive Control") of Filippo Badalamenti,
Sampath Kumar Mulagaleti, Alberto Bemporad, Boris Houska, and Mario Eduardo Villanueva,
*Configuration-Constrained Tube MPC for Tracking* (`arXiv:2405.03629v1`):

1. **Notation and weighted quadratic norms**:
   - Squared weighted quadratic form `quadNormSq` ($\|z\|_Q^2 := z^\top Q z$), positive
     semidefinite nonnegativity, convexity `convexOn_quadNormSq`, positive definite strict
     positivity and zero characterization, and Loewner decay inequality
     `quadNormSq_add_le_of_posSemidef_sub`.
   - Stacked column vector `pairVec` ($(a, b) := [a^\top \ b^\top]^\top$) on `n₁ ⊕ n₂`, horizontal
     two-block matrix `blockRow2` ($[M_1 \ \ M_2]$), and two-block diagonal matrix `blockDiag2`
     ($\mathrm{blkd}(Q_1, Q_2)$), with block positive (semi)definiteness preservation
     (`posSemidef_fromBlocks_zero`, `posDef_fromBlocks_zero`).
2. **Uncertain linear systems**:
   - Discrete-time state transition `nextState` ($x^+ = A x + B u + w$), output map `systemOutput`
     ($z = C x + D u$), and polytopic model uncertainty set `uncertaintyPolytope`
     ($\Delta := \mathrm{convh}(\{(A_1, B_1), \dots, (A_p, B_p)\})$).
3. **Robust forward invariant tubes (RFITs) and robust control invariant (RCI) sets**:
   - One-step robust forward reachable set operator `forwardReachableSets` ($\mathcal{F}(X)$),
     robust forward invariant tube predicate `IsRFIT`, robust control invariant set predicate
     `IsRCISet`, constant-tube equivalence `isRFIT_const_iff_isRCISet`, and bridge
     `isRCISet_iff_isRobustControlInvariantSet` to `Dynamics.IsRobustControlInvariantSet`.
4. **Configuration-constrained polytopic tubes**:
   - Parametric polytope `configPolytope` ($X(y) := \{x \mid F x \le y\}$), configuration cone
     `configCone` ($\mathcal{E} := \{y \mid E y \le 0\}$), joint hyperplane-vertex parameterization
     `HasVertexParameterization` ($X(y) = \mathrm{convh}(\{V_j y\})$ for $y \in \mathcal{E}$),
     vertex control extraction matrix `vertexControlMatrix` ($U_j u = u_j$), disturbance support
     `IsDisturbanceSupport` and `disturbanceSupport` ($d_i := \sup_{w \in \mathcal{W}} (F w)_i$),
     polytopic transition set `transitionSet` ($\mathbb{S}$), convexity `convex_transitionSet`,
     closedness `isClosed_transitionSet`, one-step reachability
     `configPolytope_mem_forwardReachableSets_of_mem_transitionSet`, robust forward invariance
     `isRFIT_configPolytope_of_forall_mem_transitionSet`, and RCI corollary
     `isRCISet_configPolytope_of_mem_transitionSet`.

## Main declarations

- `Papers.arxiv_2405_03629.quadNormSq`,
  `Papers.arxiv_2405_03629.convexOn_quadNormSq`,
  `Papers.arxiv_2405_03629.quadNormSq_add_le_of_posSemidef_sub`,
  `Papers.arxiv_2405_03629.pairVec`,
  `Papers.arxiv_2405_03629.blockRow2`,
  `Papers.arxiv_2405_03629.blockDiag2`,
  `Papers.arxiv_2405_03629.posSemidef_blockDiag2`,
  `Papers.arxiv_2405_03629.posDef_blockDiag2`.
- `Papers.arxiv_2405_03629.nextState`,
  `Papers.arxiv_2405_03629.systemOutput`,
  `Papers.arxiv_2405_03629.uncertaintyPolytope`,
  `Papers.arxiv_2405_03629.forwardReachableSets`,
  `Papers.arxiv_2405_03629.IsRFIT`,
  `Papers.arxiv_2405_03629.IsRCISet`,
  `Papers.arxiv_2405_03629.isRCISet_iff_isRobustControlInvariantSet`.
- `Papers.arxiv_2405_03629.configPolytope`,
  `Papers.arxiv_2405_03629.configCone`,
  `Papers.arxiv_2405_03629.HasVertexParameterization`,
  `Papers.arxiv_2405_03629.vertexControlMatrix`,
  `Papers.arxiv_2405_03629.IsDisturbanceSupport`,
  `Papers.arxiv_2405_03629.disturbanceSupport`,
  `Papers.arxiv_2405_03629.transitionSet`,
  `Papers.arxiv_2405_03629.convex_transitionSet`,
  `Papers.arxiv_2405_03629.isClosed_transitionSet`,
  `Papers.arxiv_2405_03629.configPolytope_mem_forwardReachableSets_of_mem_transitionSet`,
  `Papers.arxiv_2405_03629.isRFIT_configPolytope_of_forall_mem_transitionSet`,
  `Papers.arxiv_2405_03629.isRCISet_configPolytope_of_mem_transitionSet`.

## Source correspondence

In `cctmpc_t.tex`:
- Section 1 notation: `quadNormSq`, `pairVec`, `blockRow2`, `blockDiag2`.
- `\label{eq:system}`: `nextState`, `systemOutput`, `uncertaintyPolytope`.
- Section 2.2 (Robust Forward Invariant Tubes): `forwardReachableSets`, `IsRFIT`, `IsRCISet`,
  `isRFIT_const_iff_isRCISet`, `isRCISet_iff_isRobustControlInvariantSet`.
- `\label{eq:PolytopicRFIT}`: `configPolytope`, `configCone`, `HasVertexParameterization`.
- `\label{eq:S_definition}`: `vertexControlMatrix`, `IsDisturbanceSupport`, `disturbanceSupport`,
  `transitionSet`, `convex_transitionSet`, `isClosed_transitionSet`.
- `\label{prop:RFIT_CC}`: `configPolytope_mem_forwardReachableSets_of_mem_transitionSet`,
  `isRFIT_configPolytope_of_forall_mem_transitionSet`,
  `isRCISet_configPolytope_of_mem_transitionSet`.

## Formalization Notes

- In Section 2.2, the displayed definition of $\mathcal{F}(X)$ writes $\forall x \in \mathcal{X}$
  inside the set builder; in context (and as enforced by $V_j y \in \mathcal{X}$ in
  `\label{eq:S_definition}`), one-step reachability from $X \subseteq \mathcal{X}$ quantifies over
  $x \in X$ while requiring $X \subseteq \mathcal{X}$, as formalized in `forwardReachableSets`.
- In Section 2.3, $U_j = e_j \otimes \mathbb{I}_v$ and $d_i := \max\{Y_i w : w \in \mathcal{W}\}$
  are typographical shorthands for $U_j = e_j^\top \otimes \mathbb{I}_{n_u} \in
  \mathbb{R}^{n_u \times v n_u}$ (satisfying $U_j u_t = u_{j,t} \in \mathbb{R}^{n_u}$) and
  $d_i := \max\{F_i w : w \in \mathcal{W}\}$ (bounding the $i$-th row of $F w$).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_03629

/-! ## Section 1: Notation, Stacked Vectors, Block Matrices, and Quadratic Norms -/

section QuadNorm

variable {n : Type*} [Fintype n]

/-- Squared weighted quadratic norm $\|z\|_Q^2 := z^\top Q z$. -/
def quadNormSq (Q : Matrix n n ℝ) (z : n → ℝ) : ℝ :=
  z ⬝ᵥ (Q *ᵥ z)

/-- Definitional expansion of `quadNormSq`. -/
theorem quadNormSq_def (Q : Matrix n n ℝ) (z : n → ℝ) :
    quadNormSq Q z = z ⬝ᵥ (Q *ᵥ z) := by
  unfold quadNormSq; rfl

@[simp, grind =]
lemma quadNormSq_apply (Q : Matrix n n ℝ) (z : n → ℝ) :
    quadNormSq Q z = z ⬝ᵥ (Q *ᵥ z) := by
  unfold quadNormSq; rfl

/-- The quadratic form `quadNormSq Q` vanishes at the zero vector. -/
theorem quadNormSq_zero (Q : Matrix n n ℝ) :
    quadNormSq Q 0 = 0 := by
  simp

/-- Homogeneous scaling $\|c \cdot z\|_Q^2 = c^2 \|z\|_Q^2$ of `quadNormSq`. -/
theorem quadNormSq_smul (Q : Matrix n n ℝ) (c : ℝ) (z : n → ℝ) :
    quadNormSq Q (c • z) = c ^ 2 * quadNormSq Q z := by
  simp only [quadNormSq_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The quadratic form `quadNormSq Q` is invariant under negation. -/
theorem quadNormSq_neg (Q : Matrix n n ℝ) (z : n → ℝ) :
    quadNormSq Q (-z) = quadNormSq Q z := by
  simp [Matrix.mulVec_neg]

/-- Continuity of the quadratic form `quadNormSq Q` on `n → ℝ`. -/
theorem continuous_quadNormSq (Q : Matrix n n ℝ) :
    Continuous (quadNormSq Q) := by
  have hfn : quadNormSq Q = fun z ↦ z ⬝ᵥ (Q *ᵥ z) := funext (quadNormSq_def Q)
  rw [hfn]
  unfold dotProduct Matrix.mulVec
  fun_prop

/-- If `Q` is positive semidefinite, then $\|z\|_Q^2 \ge 0$ for all $z$. -/
theorem quadNormSq_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (z : n → ℝ) :
    0 ≤ quadNormSq Q z := by
  simpa only [quadNormSq_apply, star_trivial] using hQ.dotProduct_mulVec_nonneg z

/-- If `Q` is positive semidefinite, then `quadNormSq Q` is convex on `Set.univ`. -/
theorem convexOn_quadNormSq {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (quadNormSq Q) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hsymm : Qᵀ = Q := (Matrix.isHermitian_iff_isSymm.mp hQ.1).eq
  have hcross : z₂ ⬝ᵥ (Q *ᵥ z₁) = z₁ ⬝ᵥ (Q *ᵥ z₂) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm]
  have hdiff : 0 ≤ a * b * quadNormSq Q (z₁ - z₂) :=
    mul_nonneg (mul_nonneg ha hb) (quadNormSq_nonneg hQ (z₁ - z₂))
  have hexp_diff :
      quadNormSq Q (z₁ - z₂) =
        z₁ ⬝ᵥ (Q *ᵥ z₁) - 2 * (z₁ ⬝ᵥ (Q *ᵥ z₂)) + z₂ ⬝ᵥ (Q *ᵥ z₂) := by
    simp only [quadNormSq_apply, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
    ring
  have hexp_comb :
      quadNormSq Q (a • z₁ + b • z₂) =
        a ^ 2 * (z₁ ⬝ᵥ (Q *ᵥ z₁)) + 2 * a * b * (z₁ ⬝ᵥ (Q *ᵥ z₂)) +
          b ^ 2 * (z₂ ⬝ᵥ (Q *ᵥ z₂)) := by
    simp only [quadNormSq_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
    ring
  rw [hexp_diff] at hdiff
  rw [hexp_comb, smul_eq_mul, smul_eq_mul, quadNormSq_apply, quadNormSq_apply]
  have hident :
      a * (z₁ ⬝ᵥ (Q *ᵥ z₁)) + b * (z₂ ⬝ᵥ (Q *ᵥ z₂)) -
          (a ^ 2 * (z₁ ⬝ᵥ (Q *ᵥ z₁)) + 2 * a * b * (z₁ ⬝ᵥ (Q *ᵥ z₂)) +
            b ^ 2 * (z₂ ⬝ᵥ (Q *ᵥ z₂))) =
        a * b * (z₁ ⬝ᵥ (Q *ᵥ z₁) - 2 * (z₁ ⬝ᵥ (Q *ᵥ z₂)) + z₂ ⬝ᵥ (Q *ᵥ z₂)) := by
    linear_combination
      -(a * (z₁ ⬝ᵥ (Q *ᵥ z₁)) + b * (z₂ ⬝ᵥ (Q *ᵥ z₂))) * hab
  linarith

/-- If `Q` is positive definite, then $\|z\|_Q^2 = 0$ if and only if $z = 0$. -/
theorem quadNormSq_eq_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) (z : n → ℝ) :
    quadNormSq Q z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hQz : Q *ᵥ z = 0 :=
    hQ.posSemidef.dotProduct_mulVec_zero_iff.mp
      (by simpa only [quadNormSq_apply, star_trivial] using h)
  exact hQ.mulVec_injective (by simpa using hQz)

/-- If `Q` is positive definite and $z \ne 0$, then $\|z\|_Q^2 > 0$. -/
theorem quadNormSq_pos_of_ne_zero {Q : Matrix n n ℝ} (hQ : Q.PosDef) {z : n → ℝ} (hz : z ≠ 0) :
    0 < quadNormSq Q z :=
  lt_of_le_of_ne (quadNormSq_nonneg hQ.posSemidef z)
    (Ne.symm ((quadNormSq_eq_zero_iff hQ z).not.mpr hz))

/-- If $P - Q$ is positive semidefinite, then $\|z\|_Q^2 \le \|z\|_P^2$ for all $z$. -/
theorem quadNormSq_le_of_posSemidef_sub {P Q : Matrix n n ℝ}
    (h : (P - Q).PosSemidef) (z : n → ℝ) :
    quadNormSq Q z ≤ quadNormSq P z := by
  have h0 : 0 ≤ quadNormSq (P - Q) z := quadNormSq_nonneg h z
  simp only [quadNormSq_apply, Matrix.sub_mulVec, dotProduct_sub] at h0 ⊢
  linarith

/-- If $P - (Q + \gamma^2 P)$ is positive semidefinite, then
$\|z\|_Q^2 + \gamma^2 \|z\|_P^2 \le \|z\|_P^2$ for all $z$. -/
theorem quadNormSq_add_le_of_posSemidef_sub {P Q : Matrix n n ℝ} {γ : ℝ}
    (h : (P - (Q + γ ^ 2 • P)).PosSemidef) (z : n → ℝ) :
    quadNormSq Q z + γ ^ 2 * quadNormSq P z ≤ quadNormSq P z := by
  have h0 : 0 ≤ quadNormSq (P - (Q + γ ^ 2 • P)) z := quadNormSq_nonneg h z
  simp only [quadNormSq_apply, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0 ⊢
  linarith

end QuadNorm

section BlockNotation

variable {m₁ m₂ n₁ n₂ : Type*}

/-- Stacked column vector $(a, b) := [a^\top \ b^\top]^\top$ on `n₁ ⊕ n₂`. -/
def pairVec (a : n₁ → ℝ) (b : n₂ → ℝ) : n₁ ⊕ n₂ → ℝ :=
  Sum.elim a b

/-- Definitional expansion of `pairVec`. -/
theorem pairVec_def (a : n₁ → ℝ) (b : n₂ → ℝ) :
    pairVec a b = Sum.elim a b := by
  unfold pairVec; rfl

@[simp, grind =]
lemma pairVec_inl (a : n₁ → ℝ) (b : n₂ → ℝ) (i : n₁) :
    pairVec a b (Sum.inl i) = a i := by
  unfold pairVec; rfl

@[simp, grind =]
lemma pairVec_inr (a : n₁ → ℝ) (b : n₂ → ℝ) (j : n₂) :
    pairVec a b (Sum.inr j) = b j := by
  unfold pairVec; rfl

@[simp]
lemma pairVec_comp_inl (z : n₁ ⊕ n₂ → ℝ) :
    pairVec (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_zero :
    pairVec (0 : n₁ → ℝ) (0 : n₂ → ℝ) = 0 := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_add (a₁ a₂ : n₁ → ℝ) (b₁ b₂ : n₂ → ℝ) :
    pairVec (a₁ + a₂) (b₁ + b₂) = pairVec a₁ b₁ + pairVec a₂ b₂ := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_sub (a₁ a₂ : n₁ → ℝ) (b₁ b₂ : n₂ → ℝ) :
    pairVec (a₁ - a₂) (b₁ - b₂) = pairVec a₁ b₁ - pairVec a₂ b₂ := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_neg (a : n₁ → ℝ) (b : n₂ → ℝ) :
    pairVec (-a) (-b) = -pairVec a b := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_smul (c : ℝ) (a : n₁ → ℝ) (b : n₂ → ℝ) :
    pairVec (c • a) (c • b) = c • pairVec a b := by
  ext (i | j) <;> rfl

@[simp]
lemma pairVec_eq_zero_iff (a : n₁ → ℝ) (b : n₂ → ℝ) :
    pairVec a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · ext i; exact congr_fun h (Sum.inl i)
  · ext j; exact congr_fun h (Sum.inr j)
  · rintro ⟨rfl, rfl⟩; exact pairVec_zero

/-- Dot product of two stacked vectors decomposes as the sum of block dot products. -/
@[simp]
theorem pairVec_dotProduct_pairVec [Fintype n₁] [Fintype n₂]
    (a₁ a₂ : n₁ → ℝ) (b₁ b₂ : n₂ → ℝ) :
    pairVec a₁ b₁ ⬝ᵥ pairVec a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Action of a $2 \times 2$ block matrix `Matrix.fromBlocks` on a stacked vector `pairVec a b`. -/
@[simp]
theorem fromBlocks_mulVec_pairVec [Fintype n₁] [Fintype n₂]
    (M₁₁ : Matrix m₁ n₁ ℝ) (M₁₂ : Matrix m₁ n₂ ℝ)
    (M₂₁ : Matrix m₂ n₁ ℝ) (M₂₂ : Matrix m₂ n₂ ℝ)
    (a : n₁ → ℝ) (b : n₂ → ℝ) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ pairVec a b =
      pairVec (M₁₁ *ᵥ a + M₁₂ *ᵥ b) (M₂₁ *ᵥ a + M₂₂ *ᵥ b) := by
  ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Horizontal two-block matrix $[M_1 \ \ M_2] \in \mathbb{R}^{m_1 \times (n_1 + n_2)}$. -/
def blockRow2 (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₁ n₂ ℝ) :
    Matrix m₁ (n₁ ⊕ n₂) ℝ :=
  Matrix.of fun i ↦ Sum.elim (M₁ i) (M₂ i)

/-- Definitional expansion of `blockRow2`. -/
theorem blockRow2_def (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₁ n₂ ℝ) :
    blockRow2 M₁ M₂ = Matrix.of fun i ↦ Sum.elim (M₁ i) (M₂ i) := by
  unfold blockRow2; rfl

/-- Action of a horizontal two-block matrix `blockRow2 M₁ M₂` on a vector
$z \in \mathbb{R}^{n_1 + n_2}$. -/
@[simp]
theorem blockRow2_mulVec [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₁ n₂ ℝ) (z : n₁ ⊕ n₂ → ℝ) :
    blockRow2 M₁ M₂ *ᵥ z = M₁ *ᵥ (z ∘ Sum.inl) + M₂ *ᵥ (z ∘ Sum.inr) := by
  ext i
  simp [blockRow2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Two-block diagonal matrix $\mathrm{blkd}(Q_1, Q_2)$. -/
def blockDiag2 (Q₁ : Matrix n₁ n₁ ℝ) (Q₂ : Matrix n₂ n₂ ℝ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks Q₁ 0 0 Q₂

/-- Definitional expansion of `blockDiag2`. -/
theorem blockDiag2_def (Q₁ : Matrix n₁ n₁ ℝ) (Q₂ : Matrix n₂ n₂ ℝ) :
    blockDiag2 Q₁ Q₂ = Matrix.fromBlocks Q₁ 0 0 Q₂ := by
  unfold blockDiag2; rfl

/-- Quadratic norm of a stacked vector `pairVec a b` with respect to a block-diagonal matrix
`Matrix.fromBlocks Q₁ 0 0 Q₂` decomposes as the sum of the block quadratic norms. -/
theorem quadNormSq_fromBlocks_zero_pairVec [Fintype n₁] [Fintype n₂]
    (Q₁ : Matrix n₁ n₁ ℝ) (Q₂ : Matrix n₂ n₂ ℝ) (a : n₁ → ℝ) (b : n₂ → ℝ) :
    quadNormSq (Matrix.fromBlocks Q₁ 0 0 Q₂) (pairVec a b) =
      quadNormSq Q₁ a + quadNormSq Q₂ b := by
  simp [quadNormSq_apply]

/-- Quadratic norm of `pairVec a b` with respect to `blockDiag2 Q₁ Q₂`. -/
theorem quadNormSq_blockDiag2_pairVec [Fintype n₁] [Fintype n₂]
    (Q₁ : Matrix n₁ n₁ ℝ) (Q₂ : Matrix n₂ n₂ ℝ) (a : n₁ → ℝ) (b : n₂ → ℝ) :
    quadNormSq (blockDiag2 Q₁ Q₂) (pairVec a b) = quadNormSq Q₁ a + quadNormSq Q₂ b := by
  rw [blockDiag2_def, quadNormSq_fromBlocks_zero_pairVec]

/-- A block-diagonal matrix `Matrix.fromBlocks Q₁ 0 0 Q₂` is positive semidefinite when both
diagonal blocks `Q₁` and `Q₂` are positive semidefinite. -/
theorem posSemidef_fromBlocks_zero [Finite n₁] [Finite n₂]
    {Q₁ : Matrix n₁ n₁ ℝ} {Q₂ : Matrix n₂ n₂ ℝ}
    (h₁ : Q₁.PosSemidef) (h₂ : Q₂.PosSemidef) :
    (Matrix.fromBlocks Q₁ 0 0 Q₂).PosSemidef := by
  cases nonempty_fintype n₁
  cases nonempty_fintype n₂
  have hSymm : (Matrix.fromBlocks Q₁ 0 0 Q₂).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, (Matrix.isHermitian_iff_isSymm.mp h₁.1).eq,
      (Matrix.isHermitian_iff_isSymm.mp h₂.1).eq, Matrix.transpose_zero, Matrix.transpose_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun z ↦ ?_
  rw [← pairVec_comp_inl z]
  simpa only [star_trivial, ← quadNormSq_apply, quadNormSq_fromBlocks_zero_pairVec] using
    add_nonneg (quadNormSq_nonneg h₁ (z ∘ Sum.inl)) (quadNormSq_nonneg h₂ (z ∘ Sum.inr))

/-- `blockDiag2 Q₁ Q₂` is positive semidefinite when `Q₁` and `Q₂` are positive semidefinite. -/
theorem posSemidef_blockDiag2 [Finite n₁] [Finite n₂]
    {Q₁ : Matrix n₁ n₁ ℝ} {Q₂ : Matrix n₂ n₂ ℝ}
    (h₁ : Q₁.PosSemidef) (h₂ : Q₂.PosSemidef) :
    (blockDiag2 Q₁ Q₂).PosSemidef :=
  posSemidef_fromBlocks_zero h₁ h₂

/-- A block-diagonal matrix `Matrix.fromBlocks Q₁ 0 0 Q₂` is positive definite when both
diagonal blocks `Q₁` and `Q₂` are positive definite. -/
theorem posDef_fromBlocks_zero [Finite n₁] [Finite n₂]
    {Q₁ : Matrix n₁ n₁ ℝ} {Q₂ : Matrix n₂ n₂ ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (Matrix.fromBlocks Q₁ 0 0 Q₂).PosDef := by
  cases nonempty_fintype n₁
  cases nonempty_fintype n₂
  have hSymm : (Matrix.fromBlocks Q₁ 0 0 Q₂).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, (Matrix.isHermitian_iff_isSymm.mp h₁.1).eq,
      (Matrix.isHermitian_iff_isSymm.mp h₂.1).eq, Matrix.transpose_zero, Matrix.transpose_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun z hz ↦ ?_
  have hne : z ∘ Sum.inl ≠ 0 ∨ z ∘ Sum.inr ≠ 0 := by
    by_contra! h0
    apply hz
    rw [← pairVec_comp_inl z, h0.1, h0.2, pairVec_zero]
  rw [← pairVec_comp_inl z]
  simp only [star_trivial, ← quadNormSq_apply, quadNormSq_fromBlocks_zero_pairVec]
  rcases hne with hne₁ | hne₂
  · exact add_pos_of_pos_of_nonneg (quadNormSq_pos_of_ne_zero h₁ hne₁)
      (quadNormSq_nonneg h₂.posSemidef _)
  · exact add_pos_of_nonneg_of_pos (quadNormSq_nonneg h₁.posSemidef _)
      (quadNormSq_pos_of_ne_zero h₂ hne₂)

/-- `blockDiag2 Q₁ Q₂` is positive definite when `Q₁` and `Q₂` are positive definite. -/
theorem posDef_blockDiag2 [Finite n₁] [Finite n₂]
    {Q₁ : Matrix n₁ n₁ ℝ} {Q₂ : Matrix n₂ n₂ ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (blockDiag2 Q₁ Q₂).PosDef :=
  posDef_fromBlocks_zero h₁ h₂

end BlockNotation

/-! ## Section 2.1: Uncertain Linear Systems -/

section UncertainLinearSystems

variable {p n_x n_u n_z : Type*}

/-- One-step state transition $x^+ = A x + B u + w$ of a linear system with additive disturbance. -/
def nextState [Fintype n_x] [Fintype n_u]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) (w : n_x → ℝ) : n_x → ℝ :=
  A *ᵥ x + B *ᵥ u + w

/-- Definitional expansion of `nextState`. -/
theorem nextState_def [Fintype n_x] [Fintype n_u]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) (w : n_x → ℝ) :
    nextState A B x u w = A *ᵥ x + B *ᵥ u + w := by
  unfold nextState; rfl

@[simp, grind =]
lemma nextState_apply [Fintype n_x] [Fintype n_u]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) (w : n_x → ℝ) (i : n_x) :
    nextState A B x u w i = (A *ᵥ x) i + (B *ᵥ u) i + w i := by
  unfold nextState; rfl

/-- Output equation $z = C x + D u$ of a linear system. -/
def systemOutput [Fintype n_x] [Fintype n_u]
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) : n_z → ℝ :=
  C *ᵥ x + D *ᵥ u

/-- Definitional expansion of `systemOutput`. -/
theorem systemOutput_def [Fintype n_x] [Fintype n_u]
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) :
    systemOutput C D x u = C *ᵥ x + D *ᵥ u := by
  unfold systemOutput; rfl

@[simp, grind =]
lemma systemOutput_apply [Fintype n_x] [Fintype n_u]
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (x : n_x → ℝ) (u : n_u → ℝ) (i : n_z) :
    systemOutput C D x u i = (C *ᵥ x) i + (D *ᵥ u) i := by
  unfold systemOutput; rfl

/-- Polytopic multiplicative model uncertainty set
$\Delta := \mathrm{convh}(\{(A_1, B_1), \dots, (A_p, B_p)\})$. -/
def uncertaintyPolytope
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ) :
    Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ) :=
  convexHull ℝ (Set.range fun i ↦ (A i, B i))

/-- Definitional expansion of `uncertaintyPolytope`. -/
theorem uncertaintyPolytope_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ) :
    uncertaintyPolytope A B = convexHull ℝ (Set.range fun i ↦ (A i, B i)) := by
  unfold uncertaintyPolytope; rfl

/-- Every vertex model pair $(A_i, B_i)$ lies in `uncertaintyPolytope A B`. -/
theorem vertex_mem_uncertaintyPolytope
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ) (i : p) :
    (A i, B i) ∈ uncertaintyPolytope A B :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The model uncertainty polytope $\Delta$ is convex. -/
theorem convex_uncertaintyPolytope
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ) :
    Convex ℝ (uncertaintyPolytope A B) :=
  convex_convexHull ℝ _

end UncertainLinearSystems

/-! ## Section 2.2: Robust Forward Invariant Tubes and Robust Control Invariant Sets -/

section RobustForwardInvariantTubes

variable {n_x n_u : Type*} [Fintype n_x] [Fintype n_u]

/-- Set of one-step robust forward reachable sets $\mathcal{F}(X)$ from a state set
$X \subseteq \mathcal{X}$ under model uncertainty $\Delta$, input constraints $\mathcal{U}$, and
additive disturbances $\mathcal{W}$. -/
def forwardReachableSets
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X : Set (n_x → ℝ)) : Set (Set (n_x → ℝ)) :=
  {X_next | X ⊆ 𝒳 ∧ ∀ x ∈ X, ∃ u ∈ 𝒰, ∀ AB ∈ Δ, ∀ w ∈ 𝒲,
    nextState AB.1 AB.2 x u w ∈ X_next}

/-- Definitional expansion of `forwardReachableSets`. -/
theorem forwardReachableSets_def
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X : Set (n_x → ℝ)) :
    forwardReachableSets Δ 𝒳 𝒰 𝒲 X =
      {X_next | X ⊆ 𝒳 ∧ ∀ x ∈ X, ∃ u ∈ 𝒰, ∀ AB ∈ Δ, ∀ w ∈ 𝒲,
        nextState AB.1 AB.2 x u w ∈ X_next} := by
  unfold forwardReachableSets; rfl

@[simp, grind =]
lemma mem_forwardReachableSets_iff
    {Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)}
    {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {X X_next : Set (n_x → ℝ)} :
    X_next ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 X ↔
      X ⊆ 𝒳 ∧ ∀ x ∈ X, ∃ u ∈ 𝒰, ∀ AB ∈ Δ, ∀ w ∈ 𝒲,
        nextState AB.1 AB.2 x u w ∈ X_next := Iff.rfl

/-- A sequence of state sets $(X_t)_{t \in \mathbb{N}}$ is a Robust Forward Invariant Tube (RFIT)
if $X_{t+1} \in \mathcal{F}(X_t)$ for all $t \in \mathbb{N}$. -/
def IsRFIT
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X : ℕ → Set (n_x → ℝ)) : Prop :=
  ∀ t : ℕ, X (t + 1) ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 (X t)

/-- Definitional expansion of `IsRFIT`. -/
theorem isRFIT_def
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X : ℕ → Set (n_x → ℝ)) :
    IsRFIT Δ 𝒳 𝒰 𝒲 X = (∀ t : ℕ, X (t + 1) ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 (X t)) := by
  unfold IsRFIT; rfl

@[simp, grind =]
lemma isRFIT_iff
    {Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)}
    {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {X : ℕ → Set (n_x → ℝ)} :
    IsRFIT Δ 𝒳 𝒰 𝒲 X ↔ ∀ t : ℕ, X (t + 1) ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 (X t) := Iff.rfl

/-- A state set $X_{\mathrm{s}}$ is a Robust Control Invariant (RCI) set if
$X_{\mathrm{s}} \in \mathcal{F}(X_{\mathrm{s}})$. -/
def IsRCISet
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X_s : Set (n_x → ℝ)) : Prop :=
  X_s ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 X_s

/-- Definitional expansion of `IsRCISet`. -/
theorem isRCISet_def
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X_s : Set (n_x → ℝ)) :
    IsRCISet Δ 𝒳 𝒰 𝒲 X_s = (X_s ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 X_s) := by
  unfold IsRCISet; rfl

@[simp, grind =]
lemma isRCISet_iff
    {Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)}
    {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {X_s : Set (n_x → ℝ)} :
    IsRCISet Δ 𝒳 𝒰 𝒲 X_s ↔ X_s ∈ forwardReachableSets Δ 𝒳 𝒰 𝒲 X_s := Iff.rfl

/-- A constant sequence $X_t \equiv X_{\mathrm{s}}$ is an RFIT if and only if $X_{\mathrm{s}}$
is an RCI set. -/
theorem isRFIT_const_iff_isRCISet
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X_s : Set (n_x → ℝ)) :
    IsRFIT Δ 𝒳 𝒰 𝒲 (fun _ ↦ X_s) ↔ IsRCISet Δ 𝒳 𝒰 𝒲 X_s := by
  simp [IsRFIT, IsRCISet]

/-- Equivalence between `IsRCISet` and `Dynamics.IsRobustControlInvariantSet` with combined
multiplicative-additive disturbance carrier $\Delta \times \mathcal{W}$. -/
theorem isRCISet_iff_isRobustControlInvariantSet
    (Δ : Set (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ))
    (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) (𝒲 : Set (n_x → ℝ))
    (X_s : Set (n_x → ℝ)) :
    IsRCISet Δ 𝒳 𝒰 𝒲 X_s ↔
      Dynamics.IsRobustControlInvariantSet
        (fun x u (d : (Matrix n_x n_x ℝ × Matrix n_x n_u ℝ) × (n_x → ℝ)) ↦
          nextState d.1.1 d.1.2 x u d.2)
        𝒳 𝒰 (Δ ×ˢ 𝒲) X_s := by
  simp only [isRCISet_iff, mem_forwardReachableSets_iff,
    Dynamics.isRobustControlInvariantSet_iff, Set.mem_prod]
  refine and_congr_right' (forall₂_congr fun x _ ↦ exists_congr fun u ↦ and_congr_right' ?_)
  constructor
  · rintro h ⟨AB, w⟩ ⟨hAB, hw⟩
    exact h AB hAB w hw
  · intro h AB hAB w hw
    exact h (AB, w) ⟨hAB, hw⟩

end RobustForwardInvariantTubes

/-! ## Section 2.3: Configuration-Constrained Polytopic Tubes and Proposition 1 -/

section ConfigurationConstrainedTubes

variable {p v e m n_x n_u : Type*}

/-- Parametric configuration-constrained polytopic state set
$X(y) := \{x \in \mathbb{R}^{n_x} \mid F x \le y\}$. -/
def configPolytope [Fintype n_x] (F : Matrix m n_x ℝ) (y : m → ℝ) : Set (n_x → ℝ) :=
  {x | F *ᵥ x ≤ y}

/-- Definitional expansion of `configPolytope`. -/
theorem configPolytope_def [Fintype n_x] (F : Matrix m n_x ℝ) (y : m → ℝ) :
    configPolytope F y = {x | F *ᵥ x ≤ y} := by
  unfold configPolytope; rfl

@[simp, grind =]
lemma mem_configPolytope_iff [Fintype n_x]
    {F : Matrix m n_x ℝ} {y : m → ℝ} {x : n_x → ℝ} :
    x ∈ configPolytope F y ↔ F *ᵥ x ≤ y := Iff.rfl

/-- Every configuration-constrained polytope $X(y)$ is convex. -/
theorem convex_configPolytope [Fintype n_x] (F : Matrix m n_x ℝ) (y : m → ℝ) :
    Convex ℝ (configPolytope F y) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab k
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    a * (F *ᵥ x₁) k + b * (F *ᵥ x₂) k ≤ a * y k + b * y k :=
      add_le_add (mul_le_mul_of_nonneg_left (hx₁ k) ha) (mul_le_mul_of_nonneg_left (hx₂ k) hb)
    _ = (a + b) * y k := by ring
    _ = y k := by rw [hab, one_mul]

/-- Monotonicity of `configPolytope F y` with respect to the right-hand side parameter $y$. -/
theorem configPolytope_mono [Fintype n_x]
    (F : Matrix m n_x ℝ) {y₁ y₂ : m → ℝ} (hy : y₁ ≤ y₂) :
    configPolytope F y₁ ⊆ configPolytope F y₂ :=
  fun _ hx ↦ hx.trans hy

/-- Configuration constraint cone $\mathcal{E} := \{y \in \mathbb{R}^m \mid E y \le 0\}$. -/
def configCone [Fintype m] (E : Matrix e m ℝ) : Set (m → ℝ) :=
  {y | E *ᵥ y ≤ 0}

/-- Definitional expansion of `configCone`. -/
theorem configCone_def [Fintype m] (E : Matrix e m ℝ) :
    configCone E = {y | E *ᵥ y ≤ 0} := by
  unfold configCone; rfl

@[simp, grind =]
lemma mem_configCone_iff [Fintype m] {E : Matrix e m ℝ} {y : m → ℝ} :
    y ∈ configCone E ↔ E *ᵥ y ≤ 0 := Iff.rfl

/-- The configuration constraint cone $\mathcal{E}$ is convex. -/
theorem convex_configCone [Fintype m] (E : Matrix e m ℝ) :
    Convex ℝ (configCone E) :=
  convex_configPolytope E 0

/-- Joint hyperplane-vertex parameterization condition on the configuration cone $\mathcal{E}$:
for every $y \in \mathcal{E}$, $X(y) = \mathrm{convh}(\{V_j y \mid j \in \{1, \dots, v\}\})$. -/
def HasVertexParameterization [Fintype m] [Fintype n_x]
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ) (V : v → Matrix n_x m ℝ) : Prop :=
  ∀ y ∈ configCone E, configPolytope F y = convexHull ℝ (Set.range fun j ↦ (V j) *ᵥ y)

/-- Definitional expansion of `HasVertexParameterization`. -/
theorem hasVertexParameterization_def [Fintype m] [Fintype n_x]
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ) (V : v → Matrix n_x m ℝ) :
    HasVertexParameterization F E V =
      (∀ y ∈ configCone E, configPolytope F y = convexHull ℝ (Set.range fun j ↦ (V j) *ᵥ y)) := by
  unfold HasVertexParameterization; rfl

/-- Under `HasVertexParameterization F E V`, every parameterized vertex $V_j y$ lies in $X(y)$
whenever $y \in \mathcal{E}$. -/
theorem vertex_mem_configPolytope [Fintype m] [Fintype n_x]
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ} {V : v → Matrix n_x m ℝ}
    (hV : HasVertexParameterization F E V) {y : m → ℝ} (hy : y ∈ configCone E) (j : v) :
    V j *ᵥ y ∈ configPolytope F y := by
  rw [hV y hy]
  exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Selection matrix $U_j \in \mathbb{R}^{n_u \times (v \times n_u)}$ extracting the $j$-th
vertex control input $u_j = U_j u \in \mathbb{R}^{n_u}$ from the stacked vertex control vector
$u \in \mathbb{R}^{v n_u}$. -/
def vertexControlMatrix [DecidableEq v] [DecidableEq n_u]
    (j : v) : Matrix n_u (v × n_u) ℝ :=
  Matrix.of fun k jk ↦ if jk = (j, k) then 1 else 0

/-- Definitional expansion of `vertexControlMatrix`. -/
theorem vertexControlMatrix_def [DecidableEq v] [DecidableEq n_u] (j : v) :
    vertexControlMatrix (n_u := n_u) j =
      Matrix.of fun k jk ↦ if jk = (j, k) then 1 else 0 := by
  unfold vertexControlMatrix; rfl

/-- Applying `vertexControlMatrix j` to a stacked control vector $u$ extracts its $j$-th block
$u_{j, \cdot}$. -/
@[simp, grind =]
theorem vertexControlMatrix_mulVec [Fintype v] [Fintype n_u]
    [DecidableEq v] [DecidableEq n_u] (j : v) (u : v × n_u → ℝ) :
    vertexControlMatrix j *ᵥ u = fun k ↦ u (j, k) := by
  ext k
  simp [vertexControlMatrix, Matrix.mulVec, dotProduct]

/-- A vector $d \in \mathbb{R}^m$ bounds the facetwise disturbance effect on $\mathcal{W}$ if
$F w \le d$ for all $w \in \mathcal{W}$. -/
def IsDisturbanceSupport [Fintype n_x]
    (F : Matrix m n_x ℝ) (𝒲 : Set (n_x → ℝ)) (d : m → ℝ) : Prop :=
  ∀ w ∈ 𝒲, F *ᵥ w ≤ d

/-- Definitional expansion of `IsDisturbanceSupport`. -/
theorem isDisturbanceSupport_def [Fintype n_x]
    (F : Matrix m n_x ℝ) (𝒲 : Set (n_x → ℝ)) (d : m → ℝ) :
    IsDisturbanceSupport F 𝒲 d = (∀ w ∈ 𝒲, F *ᵥ w ≤ d) := by
  unfold IsDisturbanceSupport; rfl

@[simp, grind =]
lemma isDisturbanceSupport_iff [Fintype n_x]
    {F : Matrix m n_x ℝ} {𝒲 : Set (n_x → ℝ)} {d : m → ℝ} :
    IsDisturbanceSupport F 𝒲 d ↔ ∀ w ∈ 𝒲, F *ᵥ w ≤ d := Iff.rfl

/-- Rowwise support vector $d_i := \sup \{ (F w)_i \mid w \in \mathcal{W} \}$ of the disturbance
set $\mathcal{W}$ along the facet normals of $F$. -/
noncomputable def disturbanceSupport [Fintype n_x]
    (F : Matrix m n_x ℝ) (𝒲 : Set (n_x → ℝ)) : m → ℝ :=
  fun i ↦ sSup ((fun w ↦ (F *ᵥ w) i) '' 𝒲)

/-- Definitional expansion of `disturbanceSupport`. -/
theorem disturbanceSupport_def [Fintype n_x]
    (F : Matrix m n_x ℝ) (𝒲 : Set (n_x → ℝ)) :
    disturbanceSupport F 𝒲 = fun i ↦ sSup ((fun w ↦ (F *ᵥ w) i) '' 𝒲) := by
  unfold disturbanceSupport; rfl

@[simp, grind =]
lemma disturbanceSupport_apply [Fintype n_x]
    (F : Matrix m n_x ℝ) (𝒲 : Set (n_x → ℝ)) (i : m) :
    disturbanceSupport F 𝒲 i = sSup ((fun w ↦ (F *ᵥ w) i) '' 𝒲) := by
  unfold disturbanceSupport; rfl

/-- When the disturbance set $\mathcal{W}$ is compact, `disturbanceSupport F 𝒲` satisfies
`IsDisturbanceSupport F 𝒲 (disturbanceSupport F 𝒲)`. -/
theorem isDisturbanceSupport_disturbanceSupport [Fintype n_x]
    (F : Matrix m n_x ℝ) {𝒲 : Set (n_x → ℝ)} (h𝒲 : IsCompact 𝒲) :
    IsDisturbanceSupport F 𝒲 (disturbanceSupport F 𝒲) := by
  intro w hw i
  have hcont : Continuous (fun w' : n_x → ℝ ↦ (F *ᵥ w') i) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact le_csSup (h𝒲.image hcont).bddAbove (Set.mem_image_of_mem _ hw)

/-- When $\mathcal{W}$ is compact and nonempty, each component $d_i$ of `disturbanceSupport F 𝒲`
is attained as a maximum at some $w \in \mathcal{W}$. -/
theorem exists_mem_eq_disturbanceSupport [Fintype n_x]
    (F : Matrix m n_x ℝ) {𝒲 : Set (n_x → ℝ)} (h𝒲 : IsCompact 𝒲) (h𝒲_ne : 𝒲.Nonempty) (i : m) :
    ∃ w ∈ 𝒲, (F *ᵥ w) i = disturbanceSupport F 𝒲 i ∧
      ∀ w' ∈ 𝒲, (F *ᵥ w') i ≤ (F *ᵥ w) i := by
  have hcont : Continuous (fun w' : n_x → ℝ ↦ (F *ᵥ w') i) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  obtain ⟨w, hw, hmax⟩ := h𝒲.exists_isMaxOn h𝒲_ne hcont.continuousOn
  refine ⟨w, hw, ?_, fun w' hw' ↦ hmax hw'⟩
  exact le_antisymm
    (isDisturbanceSupport_disturbanceSupport F h𝒲 w hw i)
    (csSup_le (h𝒲_ne.image _) (by rintro _ ⟨w', hw', rfl⟩; exact hmax hw'))

variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Polytopic tube transition constraint set $\mathbb{S}$ collecting valid triples
$(y, u, y^+) \in \mathbb{R}^m \times \mathbb{R}^{v n_u} \times \mathbb{R}^m$. -/
def transitionSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    Set ((m → ℝ) × (v × n_u → ℝ) × (m → ℝ)) :=
  {tr | E *ᵥ tr.1 ≤ 0 ∧
    (∀ i : p, ∀ j : v,
      F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2) ∧
    (∀ j : v, V j *ᵥ tr.1 ∈ 𝒳) ∧
    (∀ j : v, U j *ᵥ tr.2.1 ∈ 𝒰)}

/-- Definitional expansion of `transitionSet`. -/
theorem transitionSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    transitionSet A B F E V U d 𝒳 𝒰 =
      {tr | E *ᵥ tr.1 ≤ 0 ∧
        (∀ i : p, ∀ j : v,
          F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2) ∧
        (∀ j : v, V j *ᵥ tr.1 ∈ 𝒳) ∧
        (∀ j : v, U j *ᵥ tr.2.1 ∈ 𝒰)} := by
  unfold transitionSet; rfl

@[simp, grind =]
lemma mem_transitionSet_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ)} :
    tr ∈ transitionSet A B F E V U d 𝒳 𝒰 ↔
      E *ᵥ tr.1 ≤ 0 ∧
        (∀ i : p, ∀ j : v,
          F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2) ∧
        (∀ j : v, V j *ᵥ tr.1 ∈ 𝒳) ∧
        (∀ j : v, U j *ᵥ tr.2.1 ∈ 𝒰) := Iff.rfl

/-- The tube transition set $\mathbb{S}$ is convex whenever the state constraint set
$\mathcal{X}$ and input constraint set $\mathcal{U}$ are convex. -/
theorem convex_transitionSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    Convex ℝ (transitionSet A B F E V U d 𝒳 𝒰) := by
  intro tr₁ htr₁ tr₂ htr₂ a b ha hb hab
  refine ⟨convex_configCone E htr₁.1 htr₂.1 ha hb hab, ?_, ?_, ?_⟩
  · intro i j k
    have h1 := mul_le_mul_of_nonneg_left (htr₁.2.1 i j k) ha
    have h2 := mul_le_mul_of_nonneg_left (htr₂.2.1 i j k) hb
    have hd_ab : a * d k + b * d k = d k := by linear_combination d k * hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  · intro j
    change V j *ᵥ (a • tr₁.1 + b • tr₂.1) ∈ 𝒳
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact h𝒳 (htr₁.2.2.1 j) (htr₂.2.2.1 j) ha hb hab
  · intro j
    change U j *ᵥ (a • tr₁.2.1 + b • tr₂.2.1) ∈ 𝒰
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact h𝒰 (htr₁.2.2.2 j) (htr₂.2.2.2 j) ha hb hab

/-- Helper lemma: matrix-vector multiplication `M *ᵥ ·` is continuous on finite-dimensional
real coordinate spaces. -/
private lemma continuous_mulVec {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    Continuous (fun z : β → ℝ ↦ M *ᵥ z) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- The tube transition set $\mathbb{S}$ is closed whenever $\mathcal{X}$ and $\mathcal{U}$ are
closed. -/
theorem isClosed_transitionSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (h𝒳 : IsClosed 𝒳) (h𝒰 : IsClosed 𝒰) :
    IsClosed (transitionSet A B F E V U d 𝒳 𝒰) := by
  have h1 : IsClosed {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | E *ᵥ tr.1 ≤ 0} := by
    have hEq : {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | E *ᵥ tr.1 ≤ 0} =
        ⋂ r : e, {tr | (E *ᵥ tr.1) r ≤ 0} := by
      ext tr; simp [Pi.le_def]
    rw [hEq]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    exact (continuous_apply r).comp ((continuous_mulVec E).comp continuous_fst)
  have h2 :
      IsClosed {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) |
        ∀ i : p, ∀ j : v,
          F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2} := by
    have hEq :
        {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) |
          ∀ i : p, ∀ j : v,
            F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2} =
          ⋂ i : p, ⋂ j : v, ⋂ k : m,
            {tr | (F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d) k ≤ tr.2.2 k} := by
      ext tr; simp [Pi.le_def]
    rw [hEq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_
    refine isClosed_le ?_ ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
    have hA : Continuous (fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦
        A i *ᵥ (V j *ᵥ tr.1)) :=
      (continuous_mulVec (A i)).comp ((continuous_mulVec (V j)).comp continuous_fst)
    have hB : Continuous (fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦
        B i *ᵥ (U j *ᵥ tr.2.1)) :=
      (continuous_mulVec (B i)).comp
        ((continuous_mulVec (U j)).comp (continuous_fst.comp continuous_snd))
    exact (continuous_apply k).comp
      (((continuous_mulVec F).comp (hA.add hB)).add continuous_const)
  have h3 : IsClosed {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | ∀ j : v, V j *ᵥ tr.1 ∈ 𝒳} := by
    have hEq : {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | ∀ j : v, V j *ᵥ tr.1 ∈ 𝒳} =
        ⋂ j : v, (fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦ V j *ᵥ tr.1) ⁻¹' 𝒳 := by
      ext tr; simp
    rw [hEq]
    exact isClosed_iInter fun j ↦
      h𝒳.preimage ((continuous_mulVec (V j)).comp continuous_fst)
  have h4 : IsClosed {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | ∀ j : v, U j *ᵥ tr.2.1 ∈ 𝒰} := by
    have hEq : {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) | ∀ j : v, U j *ᵥ tr.2.1 ∈ 𝒰} =
        ⋂ j : v, (fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦ U j *ᵥ tr.2.1) ⁻¹' 𝒰 := by
      ext tr; simp
    rw [hEq]
    exact isClosed_iInter fun j ↦
      h𝒰.preimage ((continuous_mulVec (U j)).comp (continuous_fst.comp continuous_snd))
  exact h1.inter (h2.inter (h3.inter h4))

/-- One-step reachability of configuration-constrained polytopic tubes: if
$(y, u, y^+) \in \mathbb{S}$, `HasVertexParameterization F E V`, `IsDisturbanceSupport F 𝒲 d`,
and $\mathcal{X}, \mathcal{U}$ are convex, then $X(y^+) \in \mathcal{F}(X(y))$. -/
theorem configPolytope_mem_forwardReachableSets_of_mem_transitionSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {y : m → ℝ} {u : v × n_u → ℝ} {y_next : m → ℝ}
    (htr : (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hV : HasVertexParameterization F E V)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    configPolytope F y_next ∈
      forwardReachableSets (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (configPolytope F y) := by
  have hy_cone : y ∈ configCone E := htr.1
  have hXy : configPolytope F y = convexHull ℝ (Set.range fun j ↦ V j *ᵥ y) := hV y hy_cone
  refine ⟨?_, ?_⟩
  · rw [hXy]
    refine convexHull_min ?_ h𝒳
    rintro _ ⟨j, rfl⟩
    exact htr.2.2.1 j
  · have h_vertex_reach :
        configPolytope F y ⊆
          {x : n_x → ℝ | ∃ u_ctrl ∈ 𝒰, ∀ i : p,
            F *ᵥ (A i *ᵥ x + B i *ᵥ u_ctrl) + d ≤ y_next} := by
      rw [hXy]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        exact ⟨U j *ᵥ u, htr.2.2.2 j, fun i ↦ htr.2.1 i j⟩
      · intro x₁ ⟨u₁, hu₁, hx₁⟩ x₂ ⟨u₂, hu₂, hx₂⟩ a b ha hb hab
        refine ⟨a • u₁ + b • u₂, h𝒰 hu₁ hu₂ ha hb hab, fun i k ↦ ?_⟩
        have h1 := mul_le_mul_of_nonneg_left (hx₁ i k) ha
        have h2 := mul_le_mul_of_nonneg_left (hx₂ i k) hb
        have hd_ab : a * d k + b * d k = d k := by linear_combination d k * hab
        have hy_ab : a * y_next k + b * y_next k = y_next k := by
          linear_combination y_next k * hab
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at h1 h2 ⊢
        linarith
    intro x hx
    obtain ⟨u_ctrl, hu_ctrl, h_vert⟩ := h_vertex_reach hx
    refine ⟨u_ctrl, hu_ctrl, ?_⟩
    have h_uncert :
        uncertaintyPolytope A B ⊆
          {AB : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ |
            F *ᵥ (AB.1 *ᵥ x + AB.2 *ᵥ u_ctrl) + d ≤ y_next} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact h_vert i
      · intro AB₁ hAB₁ AB₂ hAB₂ a b ha hb hab k
        have h1 := mul_le_mul_of_nonneg_left (hAB₁ k) ha
        have h2 := mul_le_mul_of_nonneg_left (hAB₂ k) hb
        have hd_ab : a * d k + b * d k = d k := by linear_combination d k * hab
        have hy_ab : a * y_next k + b * y_next k = y_next k := by
          linear_combination y_next k * hab
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at h1 h2 ⊢
        linarith
    intro AB hAB w hw k
    have hAB_le := h_uncert hAB k
    have hw_le := hd w hw k
    simp only [nextState_def, Matrix.mulVec_add, Pi.add_apply] at hAB_le ⊢
    linarith

/-- If $(y_t)_{t \in \mathbb{N}}$ satisfies $(y_t, u_t, y_{t+1}) \in \mathbb{S}$ for some
$u_t \in \mathbb{R}^{v n_u}$ at every time step $t \in \mathbb{N}$, then the sequence of
configuration-constrained polytopes $(X(y_t))_{t \in \mathbb{N}}$ is a Robust Forward Invariant
Tube (RFIT). -/
theorem isRFIT_configPolytope_of_forall_mem_transitionSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {y : ℕ → m → ℝ}
    (htr : ∀ t : ℕ, ∃ u_t : v × n_u → ℝ,
      (y t, u_t, y (t + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hV : HasVertexParameterization F E V)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    IsRFIT (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (fun t ↦ configPolytope F (y t)) := by
  intro t
  obtain ⟨u_t, hu_t⟩ := htr t
  exact configPolytope_mem_forwardReachableSets_of_mem_transitionSet hu_t hV hd h𝒳 h𝒰

/-- If $(y, u, y) \in \mathbb{S}$ for some $u \in \mathbb{R}^{v n_u}$, then $X(y)$ is a Robust
Control Invariant (RCI) set. -/
theorem isRCISet_configPolytope_of_mem_transitionSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {y : m → ℝ} {u : v × n_u → ℝ}
    (htr : (y, u, y) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hV : HasVertexParameterization F E V)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    IsRCISet (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (configPolytope F y) :=
  configPolytope_mem_forwardReachableSets_of_mem_transitionSet htr hV hd h𝒳 h𝒰

end ConfigurationConstrainedTubes

end Papers.arxiv_2405_03629
