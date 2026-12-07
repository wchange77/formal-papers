module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2410_03955.Smoothness

/-!
# Task-Dependent Low-Rank Text Heads and Constraint Jacobian Gram Eigenvalues

This module formalizes task-dependent low-rank CLIP text encoder heads, the constraint Jacobian
Gram matrix $\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)$, its smallest eigenvalue
$\lambda_{\min}$, the unit-sphere Courant--Fischer characterization, Rayleigh lower bounds on the
Jacobian regularity constant $\delta$, and induced `TauCeti.IsPolyakLojasiewicz` bounds for the
quadratic penalty `quadPenaltyTerm` from `arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.taskHeadMatrix`, `Papers.arxiv_2410_03955.taskTextEncoder`:
  low-rank task-adapted head matrix $W_k = W + U_k V_k^\top$ and task-specific text encoder
  $(W + U_k V_k^\top) \bar{E}_2(u, t)$.
* `Papers.arxiv_2410_03955.jacobianGramMatrix`, `Papers.arxiv_2410_03955.minGramEigenvalue`,
  `Papers.arxiv_2410_03955.norm_jacobianLinComb_sq_eq_quadForm`,
  `Papers.arxiv_2410_03955.isHermitian_jacobianGramMatrix`,
  `Papers.arxiv_2410_03955.posSemidef_jacobianGramMatrix`,
  `Papers.arxiv_2410_03955.minGramEigenvalue_nonneg`,
  `Papers.arxiv_2410_03955.minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq`,
  `Papers.arxiv_2410_03955.exists_unit_norm_jacobianLinComb_sq_eq_minGramEigenvalue`,
  `Papers.arxiv_2410_03955.isLeast_unit_norm_jacobianLinComb_sq`: Jacobian Gram matrix
  $\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)$, smallest eigenvalue $\lambda_{\min}$, and
  exact unit-sphere variational characterization.
* `Papers.arxiv_2410_03955.minGramEigenvalue_mul_norm_posPartVec_sq_le`,
  `Papers.arxiv_2410_03955.sqrt_minGramEigenvalue_mul_norm_posPartVec_le`,
  `Papers.arxiv_2410_03955.polyak_lojasiewicz_quadPenaltyTerm_of_minGramEigenvalue`,
  `Papers.arxiv_2410_03955.polyak_lojasiewicz_quadPenaltyTerm_traj_minGramEigenvalue`,
  `Papers.arxiv_2410_03955.isPolyakLojasiewicz_quadPenaltyTerm_of_minGramEigenvalue_ge`: Rayleigh
  lower bounds on the Jacobian regularity condition and induced `TauCeti.IsPolyakLojasiewicz`
  bounds for `quadPenaltyTerm`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * `\label{ass:full_rank}` Remark and `\label{sec:task-heads}` (lines 812--816, 840--849):
    `taskHeadMatrix`, `taskTextEncoder`, `jacobianGramMatrix`, `minGramEigenvalue`,
    `isLeast_unit_norm_jacobianLinComb_sq`, `minGramEigenvalue_mul_norm_posPartVec_sq_le`,
    `sqrt_minGramEigenvalue_mul_norm_posPartVec_le`,
    `polyak_lojasiewicz_quadPenaltyTerm_of_minGramEigenvalue`,
    `polyak_lojasiewicz_quadPenaltyTerm_traj_minGramEigenvalue`,
    `isPolyakLojasiewicz_quadPenaltyTerm_of_minGramEigenvalue_ge`.

## Formalization notes

* In `\label{sec:task-heads}` (line 846), the displayed Rayleigh inequality bounds squared norms
  by $\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w))$, so the corresponding lower
  bound on the unsquared regularity constant $\delta$ is
  $\sqrt{\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w))}$
  (`sqrt_minGramEigenvalue_mul_norm_posPartVec_le`), yielding PL parameter
  $\lambda_{\min} \beta / m$ in `TauCeti.IsPolyakLojasiewicz`.
* See `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open Real
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Task-Dependent Low-Rank CLIP Text Encoder Heads -/

section TaskTextEncoder

variable {UBack T : Type*} {d₂ d₁ r : ℕ}

/-- Task-adapted linear head matrix $W_k = W + U_k V_k^\top \in \mathbb{R}^{d_2 \times d_1}$
formed by adding a rank-$r$ adapter $U_k V_k^\top$ to the shared head `W`. -/
def taskHeadMatrix (W : Matrix (Fin d₂) (Fin d₁) ℝ) (Uk : Matrix (Fin d₂) (Fin r) ℝ)
    (Vk : Matrix (Fin d₁) (Fin r) ℝ) : Matrix (Fin d₂) (Fin d₁) ℝ :=
  W + Uk * (Vk)ᵀ

theorem taskHeadMatrix_def (W : Matrix (Fin d₂) (Fin d₁) ℝ) (Uk : Matrix (Fin d₂) (Fin r) ℝ)
    (Vk : Matrix (Fin d₁) (Fin r) ℝ) :
    taskHeadMatrix W Uk Vk = W + Uk * Vkᵀ := by rfl

@[simp]
theorem taskHeadMatrix_apply (W : Matrix (Fin d₂) (Fin d₁) ℝ) (Uk : Matrix (Fin d₂) (Fin r) ℝ)
    (Vk : Matrix (Fin d₁) (Fin r) ℝ) (i : Fin d₂) (j : Fin d₁) :
    taskHeadMatrix W Uk Vk i j = W i j + (Uk * Vkᵀ) i j := by rfl

/-- When $U_k V_k^\top = 0$, the task-adapted head matrix coincides with the shared head `W`. -/
theorem taskHeadMatrix_eq_of_mul_transpose_eq_zero (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    {Uk : Matrix (Fin d₂) (Fin r) ℝ} {Vk : Matrix (Fin d₁) (Fin r) ℝ} (hUV : Uk * Vkᵀ = 0) :
    taskHeadMatrix W Uk Vk = W := by
  rw [taskHeadMatrix_def, hUV, add_zero]

/-- Task-specific CLIP text encoder $E_2(u, W, U_k, V_k, t) = (W + U_k V_k^\top) \bar{E}_2(u, t)$
applying `taskHeadMatrix W Uk Vk` to the backbone text representation `backbone u t`. -/
def taskTextEncoder (backbone : UBack → T → Fin d₁ → ℝ) (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (Uk : Matrix (Fin d₂) (Fin r) ℝ) (Vk : Matrix (Fin d₁) (Fin r) ℝ) (u : UBack) (t : T) :
    Fin d₂ → ℝ :=
  taskHeadMatrix W Uk Vk *ᵥ backbone u t

theorem taskTextEncoder_def (backbone : UBack → T → Fin d₁ → ℝ) (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (Uk : Matrix (Fin d₂) (Fin r) ℝ) (Vk : Matrix (Fin d₁) (Fin r) ℝ) :
    taskTextEncoder backbone W Uk Vk = fun u t ↦ taskHeadMatrix W Uk Vk *ᵥ backbone u t := by rfl

@[simp]
theorem taskTextEncoder_apply (backbone : UBack → T → Fin d₁ → ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (Uk : Matrix (Fin d₂) (Fin r) ℝ)
    (Vk : Matrix (Fin d₁) (Fin r) ℝ) (u : UBack) (t : T) :
    taskTextEncoder backbone W Uk Vk u t = taskHeadMatrix W Uk Vk *ᵥ backbone u t := by rfl

/-- Decomposition of the task-specific text encoder into the shared linear head output plus the
low-rank task residual $(U_k V_k^\top) \bar{E}_2(u, t)$. -/
theorem taskTextEncoder_eq_add (backbone : UBack → T → Fin d₁ → ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (Uk : Matrix (Fin d₂) (Fin r) ℝ)
    (Vk : Matrix (Fin d₁) (Fin r) ℝ) (u : UBack) (t : T) :
    taskTextEncoder backbone W Uk Vk u t =
      W *ᵥ backbone u t + (Uk * Vkᵀ) *ᵥ backbone u t := by
  rw [taskTextEncoder_apply, taskHeadMatrix_def, Matrix.add_mulVec]

/-- Under the zero-product initialization $U_k V_k^\top = 0$, the task-specific text encoder
preserves the pretrained text representation $W \bar{E}_2(u, t)$ identically. -/
theorem taskTextEncoder_eq_of_mul_transpose_eq_zero (backbone : UBack → T → Fin d₁ → ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) {Uk : Matrix (Fin d₂) (Fin r) ℝ}
    {Vk : Matrix (Fin d₁) (Fin r) ℝ} (hUV : Uk * Vkᵀ = 0) (u : UBack) (t : T) :
    taskTextEncoder backbone W Uk Vk u t = W *ᵥ backbone u t := by
  rw [taskTextEncoder_apply, taskHeadMatrix_eq_of_mul_transpose_eq_zero W hUV]

end TaskTextEncoder

/-! ### 2. Constraint Jacobian Gram Matrix and Rayleigh Lower Bound on `δ` -/

section JacobianGram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Constraint Jacobian Gram matrix
$G(w) = \nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w) \in \mathbb{R}^{m \times m}$ with entries
$G(w)_{i,j} = \langle \nabla h_i(w), \nabla h_j(w) \rangle$. -/
def jacobianGramMatrix (gradH : Fin m → E → E) (w : E) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪gradH i w, gradH j w⟫_ℝ

theorem jacobianGramMatrix_def (gradH : Fin m → E → E) (w : E) :
    jacobianGramMatrix gradH w = Matrix.of fun i j ↦ ⟪gradH i w, gradH j w⟫_ℝ := by rfl

@[simp]
theorem jacobianGramMatrix_apply (gradH : Fin m → E → E) (w : E) (i j : Fin m) :
    jacobianGramMatrix gradH w i j = ⟪gradH i w, gradH j w⟫_ℝ := by rfl

/-- Exact quadratic-form identity $\|\sum_{k=1}^m \alpha_k \nabla h_k(w)\|^2 =
\boldsymbol{\alpha}^\top (\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) \boldsymbol{\alpha}$. -/
theorem norm_jacobianLinComb_sq_eq_quadForm (gradH : Fin m → E → E) (w : E) (α : Fin m → ℝ) :
    ‖jacobianLinComb gradH w α‖ ^ 2 = α ⬝ᵥ (jacobianGramMatrix gradH w *ᵥ α) := by
  rw [← real_inner_self_eq_norm_sq, jacobianLinComb_apply, sum_inner]
  simp only [dotProduct, Matrix.mulVec, jacobianGramMatrix_apply, real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]

/-- The constraint Jacobian Gram matrix is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_jacobianGramMatrix (gradH : Fin m → E → E) (w : E) :
    (jacobianGramMatrix gradH w).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm]

/-- The constraint Jacobian Gram matrix is positive semidefinite (`Matrix.PosSemidef`). -/
theorem posSemidef_jacobianGramMatrix (gradH : Fin m → E → E) (w : E) :
    (jacobianGramMatrix gradH w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_jacobianGramMatrix gradH w, fun α ↦ ?_⟩
  simpa only [star_trivial, ← norm_jacobianLinComb_sq_eq_quadForm] using
    sq_nonneg ‖jacobianLinComb gradH w α‖

/-- Smallest eigenvalue $\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w))$ of the
constraint Jacobian Gram matrix for $m > 0$, defined via `Matrix.IsHermitian.eigenvaluesInc` at
index `0`. -/
noncomputable def minGramEigenvalue (hm : 0 < m) (gradH : Fin m → E → E) (w : E) : ℝ :=
  (isHermitian_jacobianGramMatrix gradH w).eigenvaluesInc ⟨0, by simpa using hm⟩

theorem minGramEigenvalue_def (hm : 0 < m) (gradH : Fin m → E → E) (w : E) :
    minGramEigenvalue hm gradH w =
      (isHermitian_jacobianGramMatrix gradH w).eigenvaluesInc ⟨0, by simpa using hm⟩ := by rfl

/-- The smallest eigenvalue of `jacobianGramMatrix` is always nonnegative. -/
theorem minGramEigenvalue_nonneg (hm : 0 < m) (gradH : Fin m → E → E) (w : E) :
    0 ≤ minGramEigenvalue hm gradH w := by
  rw [minGramEigenvalue_def]
  exact (posSemidef_jacobianGramMatrix gradH w).eigenvaluesInc_nonneg ⟨0, by simpa using hm⟩

/-- Rayleigh lower bound on squared norms of Jacobian linear combinations:
$\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) \|\boldsymbol{\alpha}\|_2^2 \le
\|\nabla \mathbf{h}(w) \boldsymbol{\alpha}\|^2$ for all $\boldsymbol{\alpha} \in \mathbb{R}^m$. -/
theorem minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq (hm : 0 < m)
    (gradH : Fin m → E → E) (w : E) (α : Fin m → ℝ) :
    minGramEigenvalue hm gradH w * (α ⬝ᵥ α) ≤ ‖jacobianLinComb gradH w α‖ ^ 2 := by
  by_cases hα : α = 0
  · subst hα; simp
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hray :=
      (isHermitian_jacobianGramMatrix gradH w).eigenvaluesInc_zero_le_rayleighQuotient hα
    rwa [Matrix.le_rayleighQuotient_iff hα, ← norm_jacobianLinComb_sq_eq_quadForm] at hray

/-- Unit-eigenvector attainment of `minGramEigenvalue`: there exists a unit vector
$\boldsymbol{\alpha} \in \mathbb{R}^m$ with $\|\boldsymbol{\alpha}\|_2 = 1$ such that
$\|\sum_{k=1}^m \alpha_k \nabla h_k(w)\|^2 = \lambda_{\min}(G(w))$. -/
theorem exists_unit_norm_jacobianLinComb_sq_eq_minGramEigenvalue (hm : 0 < m)
    (gradH : Fin m → E → E) (w : E) :
    ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ = 1 ∧
      ‖jacobianLinComb gradH w α.ofLp‖ ^ 2 = minGramEigenvalue hm gradH w := by
  let G := jacobianGramMatrix gradH w
  have hG : G.IsHermitian := isHermitian_jacobianGramMatrix gradH w
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simpa using hm⟩
  refine ⟨b idx₀.rev, b.orthonormal.1 idx₀.rev, ?_⟩
  have heig : G.toEuclideanLin (b idx₀.rev) = hG.eigenvalues₀ idx₀.rev • b idx₀.rev :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx₀.rev
  have hquad : (b idx₀.rev).ofLp ⬝ᵥ (G *ᵥ (b idx₀.rev).ofLp) =
      ⟪b idx₀.rev, G.toEuclideanLin (b idx₀.rev)⟫_ℝ := by
    rw [real_inner_comm]
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  rw [norm_jacobianLinComb_sq_eq_quadForm, hquad, heig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 idx₀.rev, one_pow, mul_one,
    minGramEigenvalue_def]
  rfl

/-- Exact unit-sphere Courant--Fischer characterization of `minGramEigenvalue`:
$\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) =
\min_{\|\boldsymbol{\alpha}\|_2 = 1} \|\sum_{k=1}^m \alpha_k \nabla h_k(w)\|^2$. -/
theorem isLeast_unit_norm_jacobianLinComb_sq (hm : 0 < m) (gradH : Fin m → E → E) (w : E) :
    IsLeast
      {r : ℝ | ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ = 1 ∧ ‖jacobianLinComb gradH w α.ofLp‖ ^ 2 = r}
      (minGramEigenvalue hm gradH w) := by
  refine ⟨exists_unit_norm_jacobianLinComb_sq_eq_minGramEigenvalue hm gradH w, ?_⟩
  rintro r ⟨α, hα, rfl⟩
  have hdot : α.ofLp ⬝ᵥ α.ofLp = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by rw [hα, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hsq
  simpa [hdot] using minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq hm gradH w α.ofLp

/-- Squared Rayleigh lower bound specialized to the positive-part constraint vector:
$\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) \|[\mathbf{h}(w)]_+\|^2 \le
\|\nabla \mathbf{h}(w) [\mathbf{h}(w)]_+\|^2$. -/
theorem minGramEigenvalue_mul_norm_posPartVec_sq_le (hm : 0 < m) (h : Fin m → E → ℝ)
    (gradH : Fin m → E → E) (w : E) :
    minGramEigenvalue hm gradH w * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 ≤
      ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ ^ 2 := by
  have hdot : (fun k ↦ max (h k w) 0) ⬝ᵥ (fun k ↦ max (h k w) 0) =
      ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
    rw [norm_posPartVec_sq]; simp [dotProduct, sq]
  rw [← hdot]
  exact minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq hm gradH w _

/-- Square-root Rayleigh lower bound showing that
$\delta = \sqrt{\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w))}$ satisfies the
Jacobian regularity condition at `w`. -/
theorem sqrt_minGramEigenvalue_mul_norm_posPartVec_le (hm : 0 < m) (h : Fin m → E → ℝ)
    (gradH : Fin m → E → E) (w : E) :
    Real.sqrt (minGramEigenvalue hm gradH w) * ‖posPartVec (fun k ↦ h k w)‖ ≤
      ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, Real.sq_sqrt (minGramEigenvalue_nonneg hm gradH w)]
  exact minGramEigenvalue_mul_norm_posPartVec_sq_le hm h gradH w

/-- Pointwise Polyak--Łojasiewicz inequality for `quadPenaltyTerm` deduced from the smallest
Jacobian Gram eigenvalue:
$\frac{2 \lambda_{\min}(G(w)) \beta}{m} H(w) \le \|\nabla H(w)\|^2$. -/
theorem polyak_lojasiewicz_quadPenaltyTerm_of_minGramEigenvalue (hm : 0 < m) {β : ℝ}
    (hβ : 0 < β) (h : Fin m → E → ℝ) (gradH : Fin m → E → E) (w : E) :
    2 * (minGramEigenvalue hm gradH w * β / (m : ℝ)) * quadPenaltyTerm β h w ≤
      ‖quadPenaltyGrad β h gradH w‖ ^ 2 := by
  have hpl := (jacobian_full_rank_iff_polyak_lojasiewicz hm hβ (Real.sqrt_nonneg _) h gradH w).mp
    (sqrt_minGramEigenvalue_mul_norm_posPartVec_le hm h gradH w)
  rw [Real.sq_sqrt (minGramEigenvalue_nonneg hm gradH w)] at hpl
  rwa [show 2 * (minGramEigenvalue hm gradH w * β / (m : ℝ)) =
    2 * minGramEigenvalue hm gradH w * β / (m : ℝ) by ring]

/-- Trajectory-minimum regularity and pointwise Polyak--Łojasiewicz bound along a finite iterate
sequence `w : Fin (T + 1) → E`: setting
$\lambda_{\min,\mathrm{traj}} = \min_t \lambda_{\min}(\nabla \mathbf{h}(w^t)^\top
\nabla \mathbf{h}(w^t))$, every iterate satisfies both the regularity condition with
$\delta = \sqrt{\lambda_{\min,\mathrm{traj}}}$ and the PL inequality with constant
$\lambda_{\min,\mathrm{traj}} \beta / m$. -/
theorem polyak_lojasiewicz_quadPenaltyTerm_traj_minGramEigenvalue (hm : 0 < m) {β : ℝ}
    (hβ : 0 < β) (h : Fin m → E → ℝ) (gradH : Fin m → E → E) {T : ℕ}
    (w : Fin (T + 1) → E) (t : Fin (T + 1)) :
    let lamMin := Finset.univ.inf' Finset.univ_nonempty
      fun s : Fin (T + 1) ↦ minGramEigenvalue hm gradH (w s)
    Real.sqrt lamMin * ‖posPartVec (fun k ↦ h k (w t))‖ ≤
        ‖jacobianLinComb gradH (w t) (fun k ↦ max (h k (w t)) 0)‖ ∧
      2 * (lamMin * β / (m : ℝ)) * quadPenaltyTerm β h (w t) ≤
        ‖quadPenaltyGrad β h gradH (w t)‖ ^ 2 := by
  intro lamMin
  have hle : lamMin ≤ minGramEigenvalue hm gradH (w t) :=
    Finset.inf'_le (fun s : Fin (T + 1) ↦ minGramEigenvalue hm gradH (w s)) (Finset.mem_univ t)
  have hlam_nn : 0 ≤ lamMin :=
    Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ minGramEigenvalue_nonneg hm gradH (w s)
  have hreg : Real.sqrt lamMin * ‖posPartVec (fun k ↦ h k (w t))‖ ≤
      ‖jacobianLinComb gradH (w t) (fun k ↦ max (h k (w t)) 0)‖ :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)).trans
      (sqrt_minGramEigenvalue_mul_norm_posPartVec_le hm h gradH (w t))
  refine ⟨hreg, ?_⟩
  have hpl := (jacobian_full_rank_iff_polyak_lojasiewicz hm hβ (Real.sqrt_nonneg _) h gradH
    (w t)).mp hreg
  rw [Real.sq_sqrt hlam_nn] at hpl
  rwa [show 2 * (lamMin * β / (m : ℝ)) = 2 * lamMin * β / (m : ℝ) by ring]

/-- Global `TauCeti.IsPolyakLojasiewicz` condition for `quadPenaltyTerm` with parameter
$\lambda_{\min} \beta / m$ and minimum value `0`, induced by a uniform positive lower bound
`lamMin ≤ minGramEigenvalue hm gradH w`. -/
theorem isPolyakLojasiewicz_quadPenaltyTerm_of_minGramEigenvalue_ge (hm : 0 < m) {β lamMin : ℝ}
    (hβ : 0 < β) (hlam : 0 < lamMin) (h : Fin m → E → ℝ) (gradH : Fin m → E → E)
    (hbound : ∀ w : E, lamMin ≤ minGramEigenvalue hm gradH w) :
    TauCeti.IsPolyakLojasiewicz (lamMin * β / (m : ℝ)) 0 (quadPenaltyTerm β h)
      (quadPenaltyGrad β h gradH) := by
  have hpl := isPolyakLojasiewicz_quadPenaltyTerm_of_jacobian_full_rank hm hβ
    (Real.sqrt_pos.mpr hlam) (fun w ↦
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hbound w)) (norm_nonneg _)).trans
        (sqrt_minGramEigenvalue_mul_norm_posPartVec_le hm h gradH w))
  rwa [Real.sq_sqrt hlam.le] at hpl

end JacobianGram

end Papers.arxiv_2410_03955
