/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09738.GraphLaplacian

/-!
# Multiclass Graph Segmentation Energies, Gradients, Smoothness, and Strict Concavity

Variational and differential foundations for penalty-based multiclass data segmentation on weighted
undirected graphs under standard Lean axioms: semi-supervised fidelity weights, the multiclass
Ginzburg–Landau energy with smooth `L¹` multi-well potential, the quadratic pure-phase penalty
`φ(U)`, the continuous penalized energy `E(U)` and discrete binary objective `Ē(U)`, exact
second-order Taylor expansion and Riesz Fréchet gradients, explicit gradient Lipschitz smoothness
bound `L̄`, and negative-definite Hessian strict concavity in the small-penalty regime.

## Main declarations

* **Scaling matrices & fidelity bound**: `Papers.arxiv_2508_09738.onesMatrix`,
  `Papers.arxiv_2508_09738.fidelityMatrix`, `Papers.arxiv_2508_09738.sqrtFidelityMatrix`,
  `Papers.arxiv_2508_09738.omegaMax`, `Papers.arxiv_2508_09738.omegaMax_indicator_eq`.
* **Segmentation energies & penalty**: `Papers.arxiv_2508_09738.graphCutTerm`,
  `Papers.arxiv_2508_09738.multiWellPotential`, `Papers.arxiv_2508_09738.fidelityTerm`,
  `Papers.arxiv_2508_09738.ginzburgLandauEnergy`, `Papers.arxiv_2508_09738.quadPenalty`,
  `Papers.arxiv_2508_09738.penalizedEnergy`,
  `Papers.arxiv_2508_09738.penalizedEnergy_eq_trace_form`,
  `Papers.arxiv_2508_09738.binaryEnergy`.
* **Taylor expansion, Riesz gradient & smoothness**:
  `Papers.arxiv_2508_09738.hessianQuadForm`,
  `Papers.arxiv_2508_09738.penalizedEnergy_add_eq_linear_add_quad`,
  `Papers.arxiv_2508_09738.hasGradientAt_penalizedEnergy`,
  `Papers.arxiv_2508_09738.gradient_penalizedEnergy`,
  `Papers.arxiv_2508_09738.gradient_binaryEnergy`,
  `Papers.arxiv_2508_09738.gradLipschitzBound`,
  `Papers.arxiv_2508_09738.norm_gradient_penalizedEnergy_sub_le`,
  `Papers.arxiv_2508_09738.lipschitzWith_gradient_penalizedEnergy`.
* **Small-penalty strict concavity**:
  `Papers.arxiv_2508_09738.posSemidef_symNormLaplacian_add_fidelityMatrix`,
  `Papers.arxiv_2508_09738.hessianQuadForm_le`,
  `Papers.arxiv_2508_09738.hessianQuadForm_neg_of_ne_zero`,
  `Papers.arxiv_2508_09738.strictConcaveOn_univ_penalizedEnergy`,
  `Papers.arxiv_2508_09738.strictConcaveOn_feasibleSet_penalizedEnergy`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`), `\label{sec:model}`
  (`\label{gl_vv}`, and Appendix B lines 901–926): `graphCutTerm`, `multiWellPotential`,
  `fidelityTerm`, `ginzburgLandauEnergy`, `quadPenalty`, `penalizedEnergy`, `binaryEnergy`,
  `gradient_penalizedEnergy`, `gradLipschitzBound`, `norm_gradient_penalizedEnergy_sub_le`,
  `lipschitzWith_gradient_penalizedEnergy`, `strictConcaveOn_feasibleSet_penalizedEnergy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Filter Matrix PaperLib
open scoped Gradient InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. All-Ones Matrix, Fidelity Scaling Matrices, and Maximum Fidelity Weight -/

/-- All-ones matrix `\mathbf{1} ∈ ℝ^{V × κ}` with constant entry `1`. -/
def onesMatrix (V κ : Type*) : Matrix V κ ℝ := Matrix.of fun _ _ ↦ 1
/-- Definitional expansion of `onesMatrix`. -/
theorem onesMatrix_def (V κ : Type*) : onesMatrix V κ = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem onesMatrix_apply (V κ : Type*) (i : V) (j : κ) :
    onesMatrix V κ i j = 1 := by rfl
@[simp] theorem transpose_onesMatrix (V κ : Type*) : (onesMatrix V κ)ᵀ = onesMatrix κ V := by
  ext; simp

section FidelityDiag
variable {V : Type*} [DecidableEq V]

/-- Diagonal fidelity weight matrix `D_ω = \mathrm{diag}(ω)`. -/
def fidelityMatrix (ω : V → ℝ) : Matrix V V ℝ := Matrix.diagonal ω
/-- Definitional expansion of `fidelityMatrix`. -/
theorem fidelityMatrix_def (ω : V → ℝ) : fidelityMatrix ω = Matrix.diagonal ω := by rfl
@[simp, grind =] theorem fidelityMatrix_apply_self (ω : V → ℝ) (i : V) :
    fidelityMatrix ω i i = ω i := by simp [fidelityMatrix_def]
@[simp, grind =] theorem fidelityMatrix_apply_of_ne (ω : V → ℝ) {i j : V} (h : i ≠ j) :
    fidelityMatrix ω i j = 0 := by simp [fidelityMatrix_def, h]
/-- The diagonal fidelity matrix `fidelityMatrix ω` is symmetric. -/
theorem isSymm_fidelityMatrix (ω : V → ℝ) : (fidelityMatrix ω).IsSymm := Matrix.isSymm_diagonal ω
/-- The diagonal fidelity matrix `fidelityMatrix ω` is Hermitian. -/
theorem isHermitian_fidelityMatrix (ω : V → ℝ) : (fidelityMatrix ω).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_fidelityMatrix]
/-- For nonnegative node weights `ω`, `fidelityMatrix ω` is positive semidefinite. -/
theorem posSemidef_fidelityMatrix {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (fidelityMatrix ω).PosSemidef := by
  refine ⟨isHermitian_fidelityMatrix ω, fun x ↦
    Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp only [fidelityMatrix_apply_self, star_trivial]
    nlinarith [hω i, sq_nonneg (x i)]
  · simp [fidelityMatrix_apply_of_ne ω hij]
/-- Diagonal square-root fidelity matrix `D_ω^{1/2} = \mathrm{diag}(√ω)`. -/
noncomputable def sqrtFidelityMatrix (ω : V → ℝ) : Matrix V V ℝ := Matrix.diagonal fun i ↦ √(ω i)
/-- Definitional expansion of `sqrtFidelityMatrix`. -/
theorem sqrtFidelityMatrix_def (ω : V → ℝ) :
    sqrtFidelityMatrix ω = Matrix.diagonal fun i ↦ √(ω i) := by rfl
@[simp, grind =] theorem sqrtFidelityMatrix_apply_self (ω : V → ℝ) (i : V) :
    sqrtFidelityMatrix ω i i = √(ω i) := by simp [sqrtFidelityMatrix_def]
@[simp, grind =] theorem sqrtFidelityMatrix_apply_of_ne (ω : V → ℝ) {i j : V} (h : i ≠ j) :
    sqrtFidelityMatrix ω i j = 0 := by simp [sqrtFidelityMatrix_def, h]
/-- Under nonnegative node weights `ω`, `(D_ω^{1/2})² = D_ω`. -/
theorem sqrtFidelityMatrix_mul_self [Fintype V] {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    sqrtFidelityMatrix ω * sqrtFidelityMatrix ω = fidelityMatrix ω := by
  rw [sqrtFidelityMatrix_def, fidelityMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact Real.mul_self_sqrt (hω i)
end FidelityDiag

section OmegaMax
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Maximum fidelity weight `d_ω^{\max} = \max_{i ∈ V} ω_i` over a nonempty finite vertex set. -/
def omegaMax (ω : V → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty ω
/-- Definitional expansion of `omegaMax`. -/
theorem omegaMax_def (ω : V → ℝ) : omegaMax ω = Finset.univ.sup' Finset.univ_nonempty ω := by rfl
/-- Every node weight `ω i` is bounded above by `omegaMax ω`. -/
theorem le_omegaMax (ω : V → ℝ) (i : V) : ω i ≤ omegaMax ω := by
  rw [omegaMax_def]; exact Finset.le_sup' ω (Finset.mem_univ i)
/-- Upper-bound universal property of `omegaMax ω`. -/
theorem omegaMax_le_iff (ω : V → ℝ) {c : ℝ} : omegaMax ω ≤ c ↔ ∀ i, ω i ≤ c := by
  simp [omegaMax_def]
/-- Over a nonempty finite vertex set, `omegaMax ω` is attained at some vertex `i : V`. -/
theorem exists_eq_omegaMax (ω : V → ℝ) : ∃ i : V, ω i = omegaMax ω := by
  rw [omegaMax_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ω; exact ⟨i, hi.symm⟩
/-- For nonnegative weights `ω`, `0 ≤ omegaMax ω`. -/
theorem omegaMax_nonneg {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) : 0 ≤ omegaMax ω :=
  let ⟨i⟩ := ‹Nonempty V›; (hω i).trans (le_omegaMax ω i)
/-- For nonnegative weights `ω`, `|ω i| ≤ omegaMax ω` for all `i : V`. -/
theorem abs_le_omegaMax {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) (i : V) : |ω i| ≤ omegaMax ω := by
  rw [abs_of_nonneg (hω i)]; exact le_omegaMax ω i
/-- Indicator fidelity weights equal to `ω₀ ≥ 0` on a nonempty node set `S` have `omegaMax = ω₀`. -/
theorem omegaMax_indicator_eq (S : Set V) [DecidablePred (· ∈ S)] (hS : S.Nonempty)
    {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) : omegaMax (fun i ↦ if i ∈ S then ω₀ else 0) = ω₀ := by
  refine le_antisymm ((omegaMax_le_iff _).mpr fun i ↦ by split_ifs; exacts [le_rfl, hω₀]) ?_
  obtain ⟨i₀, hi₀⟩ := hS; simpa [hi₀] using le_omegaMax (fun i ↦ if i ∈ S then ω₀ else 0) i₀
end OmegaMax

/-! ### 2. Ginzburg–Landau Energy, Quadratic Penalty, Penalized Energy, and Binary Energy -/

section GraphCut
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
/-- Graph-cut Dirichlet energy `(1 / 2) ⟪U, L_s U⟫_F` associated with `symNormLaplacian W`. -/
noncomputable def graphCutTerm (W : Matrix V V ℝ) (U : Matrix V κ ℝ) : ℝ :=
  (1 / 2) * ⟪U, symNormLaplacian W * U⟫_ℝ
/-- Definitional expansion of `graphCutTerm`. -/
theorem graphCutTerm_def (W : Matrix V V ℝ) (U : Matrix V κ ℝ) :
    graphCutTerm W U = (1 / 2) * ⟪U, symNormLaplacian W * U⟫_ℝ := by rfl
/-- Trace representation `graphCutTerm W U = (1 / 2) \mathrm{tr}(Uᵀ L_s U)`. -/
theorem graphCutTerm_eq_half_trace (W : Matrix V V ℝ) (U : Matrix V κ ℝ) :
    graphCutTerm W U = (1 / 2) * (Uᵀ * symNormLaplacian W * U).trace := by
  rw [graphCutTerm_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
/-- Under symmetric nonnegative weights and positive degrees, `0 ≤ graphCutTerm W U`. -/
theorem graphCutTerm_nonneg {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) (U : Matrix V κ ℝ) : 0 ≤ graphCutTerm W U := by
  rw [graphCutTerm_def]
  exact mul_nonneg (by norm_num)
    (frobenius_inner_posSemidef_nonneg (posSemidef_symNormLaplacian hW hW_nonneg hd) U)
end GraphCut

section MultiWell
variable {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
/-- Smooth `L¹` multi-well potential `(1 / 2) ∑_i ∏_k (1 / 4) ‖u_i - e_k‖_{L¹}²`. -/
noncomputable def multiWellPotential (U : Matrix V κ ℝ) : ℝ :=
  (1 / 2) * ∑ i : V, ∏ k : κ, (1 / 4) * (∑ j : κ, |U i j - (Pi.single k 1 : κ → ℝ) j|) ^ 2
/-- Definitional expansion of `multiWellPotential`. -/
theorem multiWellPotential_def (U : Matrix V κ ℝ) : multiWellPotential U =
    (1 / 2) * ∑ i : V, ∏ k : κ, (1 / 4) * (∑ j : κ, |U i j - (Pi.single k 1 : κ → ℝ) j|) ^ 2 := by
  rfl
/-- Nonnegativity `0 ≤ multiWellPotential U` for every matrix `U`. -/
theorem multiWellPotential_nonneg (U : Matrix V κ ℝ) : 0 ≤ multiWellPotential U := by
  rw [multiWellPotential_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
/-- The multi-well potential `multiWellPotential U` vanishes iff `U ∈ binaryFeasibleSet V κ`. -/
theorem multiWellPotential_eq_zero_iff {U : Matrix V κ ℝ} :
    multiWellPotential U = 0 ↔ U ∈ binaryFeasibleSet V κ := by
  have hnn (i : V) : 0 ≤ ∏ k : κ, (1 / 4) * (∑ j : κ, |U i j - (Pi.single k 1 : κ → ℝ) j|) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  rw [multiWellPotential_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i, mem_binaryFeasibleSet_iff_forall_row]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp (h i (Finset.mem_univ i))
    have hsum : ∑ j : κ, |U i j - (Pi.single k 1 : κ → ℝ) j| = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left (by norm_num))
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum
    exact mem_binarySimplex_iff_exists_single.mpr
      ⟨k, funext fun j ↦ sub_eq_zero.mp (abs_eq_zero.mp (hj j (Finset.mem_univ j)))⟩
  · obtain ⟨k, hk⟩ := mem_binarySimplex_iff_exists_single.mp (h i)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
end MultiWell

section FidelityAndPenalty
variable {V κ : Type*} [Fintype V] [Fintype κ]
/-- Semi-supervised quadratic fidelity term `∑_i (ω_i / 2) ∑_j (UHat_{ij} - U_{ij})²`. -/
noncomputable def fidelityTerm (ω : V → ℝ) (UHat U : Matrix V κ ℝ) : ℝ :=
  ∑ i : V, (ω i / 2) * ∑ j : κ, (UHat i j - U i j) ^ 2
/-- Definitional expansion of `fidelityTerm`. -/
theorem fidelityTerm_def (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    fidelityTerm ω UHat U = ∑ i : V, (ω i / 2) * ∑ j : κ, (UHat i j - U i j) ^ 2 := by rfl
/-- Under nonnegative node weights `ω`, `0 ≤ fidelityTerm ω UHat U`. -/
theorem fidelityTerm_nonneg {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) (UHat U : Matrix V κ ℝ) :
    0 ≤ fidelityTerm ω UHat U := by
  rw [fidelityTerm_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (hω i) (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Under `0 ≤ ω`, `fidelityTerm ω UHat U = (1 / 2) ‖D_ω^{1/2} (UHat - U)‖_F²`. -/
theorem fidelityTerm_eq_half_frobenius_sq [DecidableEq V] {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (UHat U : Matrix V κ ℝ) :
    fidelityTerm ω UHat U = (1 / 2) * ‖sqrtFidelityMatrix ω * (UHat - U)‖ ^ 2 := by
  rw [fidelityTerm_def, ← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sqrtFidelityMatrix_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.sub_apply, mul_pow, Real.sq_sqrt (hω i)]; ring
/-- Frobenius inner-product form `fidelityTerm ω UHat U = (1 / 2) ⟪UHat - U, D_ω (UHat - U)⟫_F`. -/
theorem fidelityTerm_eq_half_inner [DecidableEq V] (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    fidelityTerm ω UHat U = (1 / 2) * ⟪UHat - U, fidelityMatrix ω * (UHat - U)⟫_ℝ := by
  rw [fidelityTerm_def, Matrix.frobenius_real_inner_eq_sum_mul, fidelityMatrix_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.sub_apply]; ring
/-- Multiclass graph Ginzburg–Landau energy `E_{GL}(U) = μ graphCutTerm + μ⁻¹ ψ(U) + F_ω`. -/
noncomputable def ginzburgLandauEnergy [DecidableEq V] [DecidableEq κ] (W : Matrix V V ℝ)
    (μ : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) : ℝ :=
  μ * graphCutTerm W U + μ⁻¹ * multiWellPotential U + fidelityTerm ω UHat U
/-- Definitional expansion of `ginzburgLandauEnergy`. -/
theorem ginzburgLandauEnergy_def [DecidableEq V] [DecidableEq κ] (W : Matrix V V ℝ) (μ : ℝ)
    (ω : V → ℝ) (UHat U : Matrix V κ ℝ) : ginzburgLandauEnergy W μ ω UHat U =
      μ * graphCutTerm W U + μ⁻¹ * multiWellPotential U + fidelityTerm ω UHat U := by rfl
/-- Concave quadratic pure-phase penalty `φ(U) = ⟪Uᵀ, \mathbf{1} - Uᵀ⟫_F`. -/
noncomputable def quadPenalty (U : Matrix V κ ℝ) : ℝ := ⟪Uᵀ, onesMatrix κ V - Uᵀ⟫_ℝ
/-- Definitional expansion of `quadPenalty`. -/
theorem quadPenalty_def (U : Matrix V κ ℝ) : quadPenalty U = ⟪Uᵀ, onesMatrix κ V - Uᵀ⟫_ℝ := by rfl
/-- Entrywise expansion `quadPenalty U = ∑_{i ∈ V} ∑_{j ∈ κ} U_{ij} (1 - U_{ij})`. -/
theorem quadPenalty_eq_sum_entries (U : Matrix V κ ℝ) :
    quadPenalty U = ∑ i : V, ∑ j : κ, U i j * (1 - U i j) := by
  rw [quadPenalty_def, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]; simp
/-- Row dot-product expansion `quadPenalty U = ∑_{i ∈ V} u_iᵀ (\mathbf{1} - u_i)`. -/
theorem quadPenalty_eq_sum_dotProduct (U : Matrix V κ ℝ) :
    quadPenalty U = ∑ i : V, dotProduct (U i) ((fun _ : κ ↦ (1 : ℝ)) - U i) := by
  simp [quadPenalty_eq_sum_entries, dotProduct]
/-- Trace expansion `quadPenalty U = \mathrm{tr}(U (\mathbf{1} - Uᵀ))`. -/
theorem quadPenalty_eq_trace (U : Matrix V κ ℝ) :
    quadPenalty U = (U * (onesMatrix κ V - Uᵀ)).trace := by
  rw [quadPenalty_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
/-- On `feasibleSet V κ`, the quadratic penalty `quadPenalty U` is nonnegative. -/
theorem quadPenalty_nonneg_of_mem_feasibleSet {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ) :
    0 ≤ quadPenalty U := by
  rw [quadPenalty_eq_sum_entries]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (entry_nonneg_of_mem_feasibleSet hU i j)
      (sub_nonneg.mpr (entry_le_one_of_mem_feasibleSet hU i j))
/-- For `U ∈ feasibleSet V κ`, `quadPenalty U = 0` holds iff `U ∈ binaryFeasibleSet V κ`. -/
theorem quadPenalty_eq_zero_iff_mem_binaryFeasibleSet {U : Matrix V κ ℝ}
    (hU : U ∈ feasibleSet V κ) : quadPenalty U = 0 ↔ U ∈ binaryFeasibleSet V κ := by
  have hnn (i : V) (j : κ) : 0 ≤ U i j * (1 - U i j) :=
    mul_nonneg (entry_nonneg_of_mem_feasibleSet hU i j)
      (sub_nonneg.mpr (entry_le_one_of_mem_feasibleSet hU i j))
  rw [quadPenalty_eq_sum_entries, mem_binaryFeasibleSet, and_iff_right hU,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hi).imp id fun h1 ↦ by linarith
  · rcases h i j with h0 | h0 <;> simp [h0]
end FidelityAndPenalty

section PenalizedAndBinary
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
/-- Penalty-based multiclass segmentation energy `E(U) = graphCutTerm + ε⁻¹ φ(U) + F_ω`. -/
noncomputable def penalizedEnergy (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    (UHat U : Matrix V κ ℝ) : ℝ := graphCutTerm W U + ε⁻¹ * quadPenalty U + fidelityTerm ω UHat U
/-- Definitional expansion of `penalizedEnergy`. -/
theorem penalizedEnergy_def (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    penalizedEnergy W ε ω UHat U =
      graphCutTerm W U + ε⁻¹ * quadPenalty U + fidelityTerm ω UHat U := by rfl
/-- Trace-and-Frobenius representation of `penalizedEnergy` under nonnegative weights `ω`. -/
theorem penalizedEnergy_eq_trace_form (W : Matrix V V ℝ) (ε : ℝ) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (UHat U : Matrix V κ ℝ) : penalizedEnergy W ε ω UHat U =
      (1 / 2) * (Uᵀ * symNormLaplacian W * U).trace + ε⁻¹ * (U * (onesMatrix κ V - Uᵀ)).trace +
        (1 / 2) * ‖sqrtFidelityMatrix ω * (UHat - U)‖ ^ 2 := by
  rw [penalizedEnergy_def, graphCutTerm_eq_half_trace, quadPenalty_eq_trace,
    fidelityTerm_eq_half_frobenius_sq hω]
/-- Unpenalized binary-partition objective `Ē(U) = (1 / 2) ⟪U, L_s U⟫_F + F_ω(UHat, U)`. -/
noncomputable def binaryEnergy (W : Matrix V V ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) : ℝ :=
  graphCutTerm W U + fidelityTerm ω UHat U
/-- Definitional expansion of `binaryEnergy`. -/
theorem binaryEnergy_def (W : Matrix V V ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    binaryEnergy W ω UHat U = graphCutTerm W U + fidelityTerm ω UHat U := by rfl
/-- Decomposition `E(U) = Ē(U) + ε⁻¹ φ(U)` of the penalized segmentation energy. -/
theorem penalizedEnergy_eq_binaryEnergy_add_penalty (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    (UHat U : Matrix V κ ℝ) :
    penalizedEnergy W ε ω UHat U = binaryEnergy W ω UHat U + ε⁻¹ * quadPenalty U := by
  rw [penalizedEnergy_def, binaryEnergy_def]; ring
/-- On `binaryFeasibleSet V κ`, `penalizedEnergy` coincides with `binaryEnergy`. -/
theorem penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet (W : Matrix V V ℝ) (ε : ℝ)
    (ω : V → ℝ) (UHat : Matrix V κ ℝ) {U : Matrix V κ ℝ} (hU : U ∈ binaryFeasibleSet V κ) :
    penalizedEnergy W ε ω UHat U = binaryEnergy W ω UHat U := by
  rw [penalizedEnergy_eq_binaryEnergy_add_penalty,
    (quadPenalty_eq_zero_iff_mem_binaryFeasibleSet (binaryFeasibleSet_subset_feasibleSet hU)).mpr
      hU, mul_zero, add_zero]
end PenalizedAndBinary

/-! ### 3. Quadratic Taylor Expansion, Riesz Fréchet Gradient, and Smoothness Bound -/

private lemma frobenius_inner_symm_mul {V κ : Type*} [Fintype V] [Fintype κ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (X Y : Matrix V κ ℝ) : ⟪X, A * Y⟫_ℝ = ⟪A * X, Y⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
private lemma frobenius_real_inner_smul_left {V κ : Type*} [Fintype V] [Fintype κ]
    (r : ℝ) (X Y : Matrix V κ ℝ) : ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frobenius_real_inner_smul_right {V κ : Type*} [Fintype V] [Fintype κ]
    (r : ℝ) (X Y : Matrix V κ ℝ) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]
private lemma matrix_convex_shift_left {V κ : Type*} {a b : ℝ} (hab : a + b = 1)
    (U₁ U₂ : Matrix V κ ℝ) : U₁ = (a • U₁ + b • U₂) + b • (U₁ - U₂) := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [congrArg (· * U₁ i j) hab]
private lemma matrix_convex_shift_right {V κ : Type*} {a b : ℝ} (hab : a + b = 1)
    (U₁ U₂ : Matrix V κ ℝ) : U₂ = (a • U₁ + b • U₂) + (-a) • (U₁ - U₂) := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [congrArg (· * U₂ i j) hab]
private lemma convex_quad_comb {a b : ℝ} (hab : a + b = 1) (v g q : ℝ) :
    a * (v + b * g + b ^ 2 * q) + b * (v + (-a) * g + (-a) ^ 2 * q) = v + a * b * q := by
  have hb : b = 1 - a := by linarith
  rw [hb]; ring

section QuadraticAndGradient
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
/-- Constant Hessian quadratic form `⟪D, (L_s + D_ω - (2 / ε) I) D⟫_F` of `penalizedEnergy`. -/
noncomputable def hessianQuadForm (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (D : Matrix V κ ℝ) : ℝ :=
  ⟪D, (symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)) * D⟫_ℝ
/-- Definitional expansion of `hessianQuadForm`. -/
theorem hessianQuadForm_def (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (D : Matrix V κ ℝ) :
    hessianQuadForm W ε ω D =
      ⟪D, (symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)) * D⟫_ℝ := by rfl
private lemma hessianQuadForm_smul (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (t : ℝ)
    (D : Matrix V κ ℝ) : hessianQuadForm W ε ω (t • D) = t ^ 2 * hessianQuadForm W ε ω D := by
  rw [hessianQuadForm_def, hessianQuadForm_def, Matrix.mul_smul, frobenius_real_inner_smul_left,
    frobenius_real_inner_smul_right]; ring
private lemma eventually_abs_half_hessianQuadForm_le (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ D : Matrix V κ ℝ in 𝓝 0, |(1 / 2) * hessianQuadForm W ε ω D| ≤ c * ‖D‖ := by
  let A : Matrix V V ℝ := symNormLaplacian W + fidelityMatrix ω - (2 / ε) • 1
  let C : ℝ := (1 / 2) * Matrix.maxSingularValue A + 1
  have hC : 0 < C := by dsimp only [C]; linarith [Matrix.maxSingularValue_nonneg A]
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix V κ ℝ) (div_pos hc hC)] with D hD
  have hDlt : ‖D‖ < c / C := by simpa using Metric.mem_ball.mp hD
  have hCD : C * ‖D‖ ≤ c := by linarith [(lt_div_iff₀ hC).mp hDlt]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hessianQuadForm_def]
  calc (1 / 2) * |⟪D, A * D⟫_ℝ|
      ≤ (1 / 2) * (‖D‖ * (Matrix.maxSingularValue A * ‖D‖)) := by
        gcongr; exact (abs_real_inner_le_norm D (A * D)).trans
          (mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_maxSingularValue A D) (norm_nonneg D))
    _ ≤ (C * ‖D‖) * ‖D‖ := by dsimp only [C]; nlinarith [sq_nonneg ‖D‖]
    _ ≤ c * ‖D‖ := mul_le_mul_of_nonneg_right hCD (norm_nonneg D)
private lemma binaryEnergy_eq_penalizedEnergy_zero (W : Matrix V V ℝ) (ω : V → ℝ)
    (UHat : Matrix V κ ℝ) : binaryEnergy W ω UHat = penalizedEnergy W 0 ω UHat := by
  ext U; simp [binaryEnergy_def, penalizedEnergy_def]

section SymmW
variable {W : Matrix V V ℝ} (hW : W.IsSymm)
include hW
/-- Exact second-order algebraic expansion of `penalizedEnergy` around `U` in direction `D`. -/
theorem penalizedEnergy_add_eq_linear_add_quad (ε : ℝ) (ω : V → ℝ) (UHat U D : Matrix V κ ℝ) :
    penalizedEnergy W ε ω UHat (U + D) = penalizedEnergy W ε ω UHat U +
        ⟪symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
          fidelityMatrix ω * (UHat - U), D⟫_ℝ + (1 / 2) * hessianQuadForm W ε ω D := by
  have hcut : graphCutTerm W (U + D) = graphCutTerm W U + ⟪symNormLaplacian W * U, D⟫_ℝ +
      (1 / 2) * ⟪D, symNormLaplacian W * D⟫_ℝ := by
    rw [graphCutTerm_def, graphCutTerm_def, Matrix.mul_add, inner_add_left, inner_add_right,
      inner_add_right, frobenius_inner_symm_mul (isSymm_symNormLaplacian hW) U D,
      real_inner_comm D (symNormLaplacian W * U)]; ring
  have hpen : quadPenalty (U + D) =
      quadPenalty U + ⟪onesMatrix V κ - (2 : ℝ) • U, D⟫_ℝ - ⟪D, D⟫_ℝ := by
    simp only [quadPenalty_eq_sum_entries, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfid : fidelityTerm ω UHat (U + D) = fidelityTerm ω UHat U -
      ⟪fidelityMatrix ω * (UHat - U), D⟫_ℝ + (1 / 2) * ⟪D, fidelityMatrix ω * D⟫_ℝ := by
    rw [fidelityTerm_eq_half_inner, fidelityTerm_eq_half_inner, sub_add_eq_sub_sub, Matrix.mul_sub,
      inner_sub_left, inner_sub_right, inner_sub_right,
      frobenius_inner_symm_mul (isSymm_fidelityMatrix ω) (UHat - U) D,
      real_inner_comm D (fidelityMatrix ω * (UHat - U))]; ring
  have hquad : hessianQuadForm W ε ω D =
      ⟪D, symNormLaplacian W * D⟫_ℝ + ⟪D, fidelityMatrix ω * D⟫_ℝ - (2 / ε) * ⟪D, D⟫_ℝ := by
    rw [hessianQuadForm_def, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      inner_sub_right, inner_add_right, frobenius_real_inner_smul_right]
  have hlin : ⟪symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
        fidelityMatrix ω * (UHat - U), D⟫_ℝ =
      ⟪symNormLaplacian W * U, D⟫_ℝ + ε⁻¹ * ⟪onesMatrix V κ - (2 : ℝ) • U, D⟫_ℝ -
        ⟪fidelityMatrix ω * (UHat - U), D⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, frobenius_real_inner_smul_left]
  rw [penalizedEnergy_def, penalizedEnergy_def, hcut, hpen, hfid, hquad, hlin,
    div_eq_mul_inv (2 : ℝ) ε]; ring
/-- Frobenius Riesz `HasGradientAt` derivative of `penalizedEnergy` at `U` when `W` is symmetric. -/
theorem hasGradientAt_penalizedEnergy (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    HasGradientAt (penalizedEnergy W ε ω UHat)
      (symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
        fidelityMatrix ω * (UHat - U)) U := by
  refine hasGradientAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [eventually_abs_half_hessianQuadForm_le (κ := κ) W ε ω hc] with D hD
  have hrem : penalizedEnergy W ε ω UHat (U + D) - penalizedEnergy W ε ω UHat U -
      ⟪symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
        fidelityMatrix ω * (UHat - U), D⟫_ℝ = (1 / 2) * hessianQuadForm W ε ω D := by
    linarith [penalizedEnergy_add_eq_linear_add_quad hW ε ω UHat U D]
  rwa [hrem, Real.norm_eq_abs]
/-- Pointwise Fréchet differentiability of `penalizedEnergy` at `U` when `W` is symmetric. -/
theorem differentiableAt_penalizedEnergy (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    DifferentiableAt ℝ (penalizedEnergy W ε ω UHat) U := by
  let G : Matrix V κ ℝ := symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
    fidelityMatrix ω * (UHat - U)
  let l : Matrix V κ ℝ →ₗ[ℝ] ℝ :=
    { toFun D := ⟪G, D⟫_ℝ, map_add' X Y := inner_add_right G X Y,
      map_smul' r X := by rw [frobenius_real_inner_smul_right]; rfl }
  let L : Matrix V κ ℝ →L[ℝ] ℝ :=
    l.mkContinuous ‖G‖ fun D ↦ by simpa [l, Real.norm_eq_abs] using abs_real_inner_le_norm G D
  refine ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)⟩
  filter_upwards [eventually_abs_half_hessianQuadForm_le (κ := κ) W ε ω hc] with D hD
  have hrem : penalizedEnergy W ε ω UHat (U + D) - penalizedEnergy W ε ω UHat U - L D =
      (1 / 2) * hessianQuadForm W ε ω D := by
    change penalizedEnergy W ε ω UHat (U + D) - penalizedEnergy W ε ω UHat U - ⟪G, D⟫_ℝ = _
    linarith [penalizedEnergy_add_eq_linear_add_quad hW ε ω UHat U D]
  rw [Real.norm_eq_abs]; exact congrArg abs hrem ▸ hD
/-- Global Fréchet differentiability of `penalizedEnergy` when `W` is symmetric. -/
theorem differentiable_penalizedEnergy (ε : ℝ) (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    Differentiable ℝ (penalizedEnergy W ε ω UHat) :=
  fun U ↦ differentiableAt_penalizedEnergy hW ε ω UHat U
/-- Continuity of `penalizedEnergy` on `Matrix V κ ℝ` when `W` is symmetric. -/
theorem continuous_penalizedEnergy (ε : ℝ) (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    Continuous (penalizedEnergy W ε ω UHat) :=
  (differentiable_penalizedEnergy hW ε ω UHat).continuous
/-- Explicit matrix formula `∇ E(U) = L_s U + ε⁻¹ (\mathbf{1} - 2 U) - D_ω (UHat - U)`. -/
theorem gradient_penalizedEnergy (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    ∇ (penalizedEnergy W ε ω UHat) U =
      symNormLaplacian W * U + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) -
        fidelityMatrix ω * (UHat - U) :=
  (hasGradientAt_penalizedEnergy hW ε ω UHat U).gradient
/-- Second-order Taylor expansion of `penalizedEnergy` via `∇ E(U)` and `hessianQuadForm`. -/
theorem penalizedEnergy_add_eq (ε : ℝ) (ω : V → ℝ) (UHat U D : Matrix V κ ℝ) :
    penalizedEnergy W ε ω UHat (U + D) = penalizedEnergy W ε ω UHat U +
      ⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ + (1 / 2) * hessianQuadForm W ε ω D := by
  rw [gradient_penalizedEnergy hW, penalizedEnergy_add_eq_linear_add_quad hW]
/-- Frobenius Riesz `HasGradientAt` derivative of `binaryEnergy` at `U` when `W` is symmetric. -/
theorem hasGradientAt_binaryEnergy (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    HasGradientAt (binaryEnergy W ω UHat)
      (symNormLaplacian W * U - fidelityMatrix ω * (UHat - U)) U := by
  rw [binaryEnergy_eq_penalizedEnergy_zero]; simpa using hasGradientAt_penalizedEnergy hW 0 ω UHat U
/-- Global Fréchet differentiability of `binaryEnergy` on `Matrix V κ ℝ` when `W` is symmetric. -/
theorem differentiable_binaryEnergy (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    Differentiable ℝ (binaryEnergy W ω UHat) := by
  rw [binaryEnergy_eq_penalizedEnergy_zero]; exact differentiable_penalizedEnergy hW 0 ω UHat
/-- Continuity of `binaryEnergy` on `Matrix V κ ℝ` when `W` is symmetric. -/
theorem continuous_binaryEnergy (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    Continuous (binaryEnergy W ω UHat) := (differentiable_binaryEnergy hW ω UHat).continuous
/-- Explicit formula `∇ Ē(U) = L_s U - D_ω (UHat - U)` for the gradient of `binaryEnergy`. -/
theorem gradient_binaryEnergy (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    ∇ (binaryEnergy W ω UHat) U = symNormLaplacian W * U - fidelityMatrix ω * (UHat - U) :=
  (hasGradientAt_binaryEnergy hW ω UHat U).gradient
end SymmW
end QuadraticAndGradient

section LipschitzGradient
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
/-- Explicit upper bound `L̄ = λ_{\max}(L_s) + 2 / ε + d_ω^{\max}` on the gradient Lipschitz
constant of `penalizedEnergy`. -/
noncomputable def gradLipschitzBound {W : Matrix V V ℝ} (hW : W.IsSymm) (ε : ℝ) (ω : V → ℝ) : ℝ :=
  (isHermitian_symNormLaplacian hW).maxEigenvalue + 2 / ε + omegaMax ω
/-- Definitional expansion of `gradLipschitzBound`. -/
theorem gradLipschitzBound_def {W : Matrix V V ℝ} (hW : W.IsSymm) (ε : ℝ) (ω : V → ℝ) :
    gradLipschitzBound hW ε ω =
      (isHermitian_symNormLaplacian hW).maxEigenvalue + 2 / ε + omegaMax ω := by rfl
/-- Positivity `0 < gradLipschitzBound hW ε ω` for `0 ≤ W`, positive degrees, `0 < ε`, `0 ≤ ω`. -/
theorem gradLipschitzBound_pos {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) {ε : ℝ} (hε : 0 < ε) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    0 < gradLipschitzBound hW ε ω := by
  rw [gradLipschitzBound_def]
  linarith [maxEigenvalue_nonneg (posSemidef_symNormLaplacian hW hW_nonneg hd),
    div_pos zero_lt_two hε, omegaMax_nonneg hω]
/-- Nonnegativity `0 ≤ gradLipschitzBound hW ε ω` under the standing graph and penalty bounds. -/
theorem gradLipschitzBound_nonneg {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ε : ℝ} (hε : 0 < ε)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) : 0 ≤ gradLipschitzBound hW ε ω :=
  (gradLipschitzBound_pos hW hW_nonneg hd hε hω).le

section MatrixLipschitz
variable {κ : Type*} [Fintype κ] {W : Matrix V V ℝ} (hW : W.IsSymm)
  (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ε : ℝ} (hε : 0 < ε)
  {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
include hW hW_nonneg hd hε hω
/-- Frobenius Lipschitz bound `‖∇ E(U₁) - ∇ E(U₂)‖_F ≤ L̄ ‖U₁ - U₂‖_F` for `penalizedEnergy`. -/
theorem norm_gradient_penalizedEnergy_sub_le (UHat U₁ U₂ : Matrix V κ ℝ) :
    ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      gradLipschitzBound hW ε ω * ‖U₁ - U₂‖ := by
  have hpen_diff : ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₁) -
      ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₂) = -((2 / ε) • (U₁ - U₂)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, onesMatrix_apply,
      smul_eq_mul, div_eq_mul_inv]; ring
  have hdiff : ∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂ =
      symNormLaplacian W * (U₁ - U₂) - (2 / ε) • (U₁ - U₂) + fidelityMatrix ω * (U₁ - U₂) := by
    rw [gradient_penalizedEnergy hW, gradient_penalizedEnergy hW]
    calc (symNormLaplacian W * U₁ + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₁) -
            fidelityMatrix ω * (UHat - U₁)) -
          (symNormLaplacian W * U₂ + ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₂) -
            fidelityMatrix ω * (UHat - U₂))
        = (symNormLaplacian W * U₁ - symNormLaplacian W * U₂) +
            (ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₁) - ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U₂)) +
            (fidelityMatrix ω * (UHat - U₂) - fidelityMatrix ω * (UHat - U₁)) := by abel
      _ = symNormLaplacian W * (U₁ - U₂) - (2 / ε) • (U₁ - U₂) +
            fidelityMatrix ω * (U₁ - U₂) := by
          rw [← Matrix.mul_sub, hpen_diff, ← Matrix.mul_sub, sub_sub_sub_cancel_left]; abel
  have h₁ : ‖symNormLaplacian W * (U₁ - U₂)‖ ≤
      (isHermitian_symNormLaplacian hW).maxEigenvalue * ‖U₁ - U₂‖ := by
    rw [← maxSingularValue_eq_maxEigenvalue (posSemidef_symNormLaplacian hW hW_nonneg hd)]
    exact frobenius_norm_mul_le_maxSingularValue (symNormLaplacian W) (U₁ - U₂)
  have h₂ : ‖(2 / ε) • (U₁ - U₂)‖ = (2 / ε) * ‖U₁ - U₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_two hε)]
  have h₃ : ‖fidelityMatrix ω * (U₁ - U₂)‖ ≤ omegaMax ω * ‖U₁ - U₂‖ := by
    rw [fidelityMatrix_def]
    exact frobenius_norm_diagonal_mul_le ω (omegaMax_nonneg hω) (abs_le_omegaMax hω) (U₁ - U₂)
  rw [hdiff, gradLipschitzBound_def]
  linarith [norm_add_le (symNormLaplacian W * (U₁ - U₂) - (2 / ε) • (U₁ - U₂))
    (fidelityMatrix ω * (U₁ - U₂)),
    norm_sub_le (symNormLaplacian W * (U₁ - U₂)) ((2 / ε) • (U₁ - U₂))]
/-- `LipschitzWith` smoothness of `∇ (penalizedEnergy W ε ω UHat)` with `gradLipschitzBound`. -/
theorem lipschitzWith_gradient_penalizedEnergy (UHat : Matrix V κ ℝ) :
    LipschitzWith (Real.toNNReal (gradLipschitzBound hW ε ω))
      (∇ (penalizedEnergy W ε ω UHat)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun U₁ U₂ ↦ ?_
  rw [Real.coe_toNNReal _ (gradLipschitzBound_nonneg hW hW_nonneg hd hε hω)]
  exact norm_gradient_penalizedEnergy_sub_le hW hW_nonneg hd hε hω UHat U₁ U₂
end MatrixLipschitz
end LipschitzGradient

/-! ### 4. Strict Concavity of the Penalized Energy in the Small-Penalty Regime -/

/-- Under symmetric nonnegative weights, positive degrees, and `0 ≤ ω`, `L_s + D_ω` is PSD. -/
theorem posSemidef_symNormLaplacian_add_fidelityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (symNormLaplacian W + fidelityMatrix ω).PosSemidef :=
  (posSemidef_symNormLaplacian hW hW_nonneg hd).add (posSemidef_fidelityMatrix hω)

section StrictConcavity
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ]
  {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
  (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
include hW hW_nonneg hd hω
/-- Spectral upper bound `hessianQuadForm W ε ω D ≤ (λ_{\max}(L_s + D_ω) - 2 / ε) ‖D‖_F²`. -/
theorem hessianQuadForm_le (ε : ℝ) (D : Matrix V κ ℝ) : hessianQuadForm W ε ω D ≤
      ((posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω).isHermitian.maxEigenvalue
        - 2 / ε) * ‖D‖ ^ 2 := by
  rw [hessianQuadForm_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, inner_sub_right,
    frobenius_real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [frobenius_inner_posSemidef_le_maxEigenvalue
    (posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω) D]

section SmallPenalty
variable {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
  (hεBar : εBar *
    (posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω).isHermitian.maxEigenvalue <
    2)
include hε hε_le hεBar
/-- Negative definiteness `hessianQuadForm W ε ω D < 0` for `D ≠ 0` when `0 < ε ≤ εBar` and
`εBar * λ_{\max}(L_s + D_ω) < 2`. -/
theorem hessianQuadForm_neg_of_ne_zero {D : Matrix V κ ℝ} (hD : D ≠ 0) :
    hessianQuadForm W ε ω D < 0 := by
  let hPSD := posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω
  have hε_lt : ε * hPSD.isHermitian.maxEigenvalue < 2 :=
    (mul_le_mul_of_nonneg_right hε_le (maxEigenvalue_nonneg hPSD)).trans_lt hεBar
  have hcoef_neg : hPSD.isHermitian.maxEigenvalue - 2 / ε < 0 :=
    sub_neg.mpr ((lt_div_iff₀ hε).mpr (by linarith))
  exact (hessianQuadForm_le hW hW_nonneg hd hω ε D).trans_lt
    (mul_neg_of_neg_of_pos hcoef_neg (sq_pos_of_pos (norm_pos_iff.mpr hD)))
/-- Strict concavity of `penalizedEnergy` on `Set.univ` for `0 < ε ≤ εBar` with
`εBar * λ_{\max}(L_s + D_ω) < 2`. -/
theorem strictConcaveOn_univ_penalizedEnergy (UHat : Matrix V κ ℝ) :
    StrictConcaveOn ℝ Set.univ (penalizedEnergy W ε ω UHat) := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ hne a b ha hb hab ↦ ?_⟩
  let M : Matrix V κ ℝ := a • U₁ + b • U₂
  let D : Matrix V κ ℝ := U₁ - U₂
  have hexp₁ := penalizedEnergy_add_eq_linear_add_quad hW ε ω UHat M (b • D)
  have hexp₂ := penalizedEnergy_add_eq_linear_add_quad hW ε ω UHat M ((-a) • D)
  rw [← matrix_convex_shift_left hab U₁ U₂, frobenius_real_inner_smul_right,
    hessianQuadForm_smul, ← mul_assoc (1 / 2 : ℝ), mul_comm (1 / 2 : ℝ) (b ^ 2),
    mul_assoc] at hexp₁
  rw [← matrix_convex_shift_right hab U₁ U₂, frobenius_real_inner_smul_right,
    hessianQuadForm_smul, ← mul_assoc (1 / 2 : ℝ), mul_comm (1 / 2 : ℝ) ((-a) ^ 2),
    mul_assoc] at hexp₂
  have hcomb : a • penalizedEnergy W ε ω UHat U₁ + b • penalizedEnergy W ε ω UHat U₂ =
      penalizedEnergy W ε ω UHat M + a * b * ((1 / 2) * hessianQuadForm W ε ω D) := by
    simp only [smul_eq_mul]; rw [hexp₁, hexp₂]; exact convex_quad_comb hab _ _ _
  have hneg : hessianQuadForm W ε ω D < 0 :=
    hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar (sub_ne_zero.mpr hne)
  linarith [mul_neg_of_pos_of_neg (mul_pos ha hb)
    (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 2) hneg)]
/-- Strict concavity of `penalizedEnergy` on `feasibleSet V κ` for `0 < ε ≤ εBar` with
`εBar * λ_{\max}(L_s + D_ω) < 2`. -/
theorem strictConcaveOn_feasibleSet_penalizedEnergy (UHat : Matrix V κ ℝ) :
    StrictConcaveOn ℝ (feasibleSet V κ) (penalizedEnergy W ε ω UHat) :=
  (strictConcaveOn_univ_penalizedEnergy hW hW_nonneg hd hω hε hε_le hεBar UHat).subset
    (Set.subset_univ _) convex_feasibleSet
end SmallPenalty
end StrictConcavity

end Papers.arxiv_2508_09738
