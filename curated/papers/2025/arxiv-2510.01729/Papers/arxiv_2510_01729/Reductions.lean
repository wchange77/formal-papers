module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01729.Duality

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# General Regression Reductions and Small-$q$ Duality

Formalization of Appendices B and C of Ene–Nguyen–Vladu (`arXiv:2510.01729v1`) under standard
Lean axioms:

- **Appendix B (`omitted-proofs.tex:32-107`)**: reduces general $\min_{Ax=b}\|Nx - v\|_p$ to the
  augmented affine-constrained system $\min_{\widetilde{A}[x;z]=[v;b]}\|z\|_p$
  (`general_reg_feas_iff`, `general_reg_minVal_eq`, `general_reg_approx_reduction`), proves the
  two-solve Schur-complement solver for $\min_{Ax=b}\langle r,(Nx-v)^2\rangle$ under
  `Function.Injective N.mulVec` (`general_reg_schur_solve`), and exhibits an `N = 0` witness
  (`appendix_b_degenerate_N_witness`) showing why full column rank is required.
- **Appendix C (`omitted-proofs.tex:109-168`)**: establishes conjugate-exponent identities
  (`dualExp_props`), weak and strong duality for $1 < q < 2$ and $p = q / (q - 1) > 2$
  (`smallP_weak_duality`, `smallP_weak_duality_normalized`, `smallP_strong_duality`,
  `smallP_dual_min_eq`), the affine subspace reduction
  $\{z \mid Pz = 0 \wedge x_0^\top z = 1\} = \{A^\top y \mid b^\top y = 1\}$
  (`smallP_affine_reduction`, `smallP_affine_reduction_lpMinVal`), exact primal recovery
  (`smallP_exact_primal_recovery`), and pseudoinverse residual correction
  (`smallP_residual_correction`).

## Source notes

- `omitted-proofs.tex:88-104` writes `(Nᵀ R N)^+`, failing `Ax = b` when `N` is rank-deficient
  (`appendix_b_degenerate_N_witness`); `Function.Injective N.mulVec` ensures `Nᵀ R N` is
  positive definite and invertible (`general_reg_schur_solve`).
- Normalized minor source typos: `omitted-proofs.tex:102` (`b - N(...)` vs `b - A(...)`) and
  `109, 116` (`1 ≤ q < 2` vs `1 < q < 2` for finite conjugate exponent `p = q / (q - 1)`).
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-! ### 1. Appendix B: General Regression Reduction (`omitted-proofs.tex:32-107`) -/

section AppendixB

variable {m n s : ℕ}

/-- Augmented matrix `[N, -I; A, 0]` (`omitted-proofs.tex:48-50`). -/
def generalRegAugMatrix (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin s) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks N (-1 : Matrix (Fin m) (Fin m) ℝ) A (0 : Matrix (Fin s) (Fin m) ℝ)

/-- Definitional formula for `generalRegAugMatrix`. -/
theorem generalRegAugMatrix_def (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ) :
    generalRegAugMatrix N A =
      Matrix.fromBlocks N (-1 : Matrix (Fin m) (Fin m) ℝ) A (0 : Matrix (Fin s) (Fin m) ℝ) := by
  rfl

/-- Entrywise evaluation of `generalRegAugMatrix`. -/
@[simp, grind =]
theorem generalRegAugMatrix_apply (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (i : Fin m ⊕ Fin s) (j : Fin n ⊕ Fin m) : generalRegAugMatrix N A i j =
      Matrix.fromBlocks N (-1 : Matrix (Fin m) (Fin m) ℝ) A (0 : Matrix (Fin s) (Fin m) ℝ) i j := by
  rfl

/-- Block matrix-vector product for `generalRegAugMatrix`. -/
@[simp, grind =]
theorem generalRegAugMatrix_mulVec (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) :
    generalRegAugMatrix N A *ᵥ Sum.elim x z = Sum.elim (N *ᵥ x - z) (A *ᵥ x) := by
  rw [generalRegAugMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

/-- Augmented right-hand side `[v; b]` (`omitted-proofs.tex:54-56`). -/
def generalRegAugRhs (v : Fin m → ℝ) (b : Fin s → ℝ) : Fin m ⊕ Fin s → ℝ := Sum.elim v b

/-- Definitional formula for `generalRegAugRhs`. -/
theorem generalRegAugRhs_def (v : Fin m → ℝ) (b : Fin s → ℝ) :
    generalRegAugRhs v b = Sum.elim v b := by rfl

/-- Coordinate evaluation of `generalRegAugRhs`. -/
@[simp, grind =]
theorem generalRegAugRhs_apply (v : Fin m → ℝ) (b : Fin s → ℝ) (i : Fin m ⊕ Fin s) :
    generalRegAugRhs v b i = Sum.elim v b i := by rfl

/-- Optimal value `sInf {‖N *ᵥ x - v‖_p | A *ᵥ x = b}` (`omitted-proofs.tex:41`). -/
noncomputable def generalRegMinVal (N : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin s) (Fin n) ℝ) (v : Fin m → ℝ) (b : Fin s → ℝ) (p : ℝ) : ℝ :=
  sInf ((fun x : Fin n → ℝ ↦ lpNormVec p (N *ᵥ x - v)) '' {x : Fin n → ℝ | A *ᵥ x = b})

/-- Definitional formula for `generalRegMinVal`. -/
theorem generalRegMinVal_def (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (p : ℝ) : generalRegMinVal N A v b p =
      sInf ((fun x : Fin n → ℝ ↦ lpNormVec p (N *ᵥ x - v)) '' {x : Fin n → ℝ | A *ᵥ x = b}) := by
  rfl

/-- Nonnegativity of `generalRegMinVal`. -/
theorem generalRegMinVal_nonneg (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (p : ℝ) : 0 ≤ generalRegMinVal N A v b p := by
  rw [generalRegMinVal_def]
  exact Real.sInf_nonneg fun _ ⟨x, _, hy⟩ ↦ hy ▸ lpNormVec_nonneg p _

/-- Upper bound on `generalRegMinVal` from any feasible point. -/
theorem generalRegMinVal_le {N : Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin s) (Fin n) ℝ}
    {v : Fin m → ℝ} {b : Fin s → ℝ} (p : ℝ) {x : Fin n → ℝ} (hx : A *ᵥ x = b) :
    generalRegMinVal N A v b p ≤ lpNormVec p (N *ᵥ x - v) := by
  rw [generalRegMinVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ lpNormVec_nonneg p _⟩ (Set.mem_image_of_mem _ hx)

/-- Feasibility equivalence for the augmented system (`omitted-proofs.tex:68-71`). -/
theorem general_reg_feas_iff (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    generalRegAugMatrix N A *ᵥ Sum.elim x z = Sum.elim v b ↔ z = N *ᵥ x - v ∧ A *ᵥ x = b := by
  rw [generalRegAugMatrix_mulVec]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hz, hx⟩ ↦ by subst hz hx; simp⟩
  · ext i; have hi := congrFun h (Sum.inl i); simp only [Sum.elim_inl, Pi.sub_apply] at hi ⊢
    linarith
  · ext j; simpa only [Sum.elim_inr] using congrFun h (Sum.inr j)

/-- Exact infimum equality between `min_{Ax=b} ‖Nx - v‖_p` and
`min_{A_tilde [x; z] = [v; b]} ‖z‖_p` (`omitted-proofs.tex:48-58`). -/
theorem general_reg_minVal_eq (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (p : ℝ) : generalRegMinVal N A v b p =
      sInf ((fun w : Fin n ⊕ Fin m → ℝ ↦ lpNormVec p (w ∘ Sum.inr)) ''
        {w : Fin n ⊕ Fin m → ℝ | generalRegAugMatrix N A *ᵥ w = generalRegAugRhs v b}) := by
  rw [generalRegMinVal_def]; congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Sum.elim x (N *ᵥ x - v), (general_reg_feas_iff N A v b _ _).mpr ⟨rfl, hx⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩; change generalRegAugMatrix N A *ᵥ w = Sum.elim v b at hw
    rw [← Sum.elim_comp_inl_inr w, general_reg_feas_iff] at hw
    exact ⟨w ∘ Sum.inl, hw.2, congrArg (lpNormVec p) hw.1.symm⟩

/-- Approximation reduction (`omitted-proofs.tex:42-60`). -/
theorem general_reg_approx_reduction {N : Matrix (Fin m) (Fin n) ℝ}
    {A : Matrix (Fin s) (Fin n) ℝ} {v : Fin m → ℝ} {b : Fin s → ℝ} {p ε : ℝ}
    {x : Fin n → ℝ} {z : Fin m → ℝ}
    (hfeas : generalRegAugMatrix N A *ᵥ Sum.elim x z = generalRegAugRhs v b)
    (happrox : lpNormVec p z ≤ (1 + ε) *
      sInf ((fun w : Fin n ⊕ Fin m → ℝ ↦ lpNormVec p (w ∘ Sum.inr)) ''
        {w : Fin n ⊕ Fin m → ℝ | generalRegAugMatrix N A *ᵥ w = generalRegAugRhs v b})) :
    A *ᵥ x = b ∧ lpNormVec p (N *ᵥ x - v) ≤ (1 + ε) * generalRegMinVal N A v b p := by
  rw [generalRegAugRhs_def, general_reg_feas_iff] at hfeas; obtain ⟨rfl, hAx⟩ := hfeas
  exact ⟨hAx, by rwa [← general_reg_minVal_eq] at happrox⟩

/-- Normal-equation Hessian `Nᵀ * Matrix.diagonal r * N` (`omitted-proofs.tex:81`). -/
noncomputable def generalRegHessian (N : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Nᵀ * Matrix.diagonal r * N

/-- Definitional formula for `generalRegHessian`. -/
theorem generalRegHessian_def (N : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    generalRegHessian N r = Nᵀ * Matrix.diagonal r * N := by rfl

/-- Entrywise evaluation of `generalRegHessian`. -/
@[simp, grind =]
theorem generalRegHessian_apply (N : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (i j : Fin n) :
    generalRegHessian N r i j = (Nᵀ * Matrix.diagonal r * N) i j := by rfl

/-- Two-solve Schur-complement solver for `min_{Ax=b} ⟨r, (Nx - v)^2⟩`
(`omitted-proofs.tex:88-104`). -/
noncomputable def generalRegSchurSol (N : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin s) (Fin n) ℝ) (v : Fin m → ℝ) (b : Fin s → ℝ) (r : Fin m → ℝ) :
    Fin n → ℝ :=
  let H := generalRegHessian N r
  let u0 := H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
  u0 + H⁻¹ *ᵥ (Aᵀ *ᵥ ((A * H⁻¹ * Aᵀ).pinv *ᵥ (b - A *ᵥ u0)))

/-- Definitional formula for `generalRegSchurSol`. -/
theorem generalRegSchurSol_def (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (r : Fin m → ℝ) : generalRegSchurSol N A v b r =
      let H := generalRegHessian N r
      let u0 := H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
      u0 + H⁻¹ *ᵥ (Aᵀ *ᵥ ((A * H⁻¹ * Aᵀ).pinv *ᵥ (b - A *ᵥ u0))) := by rfl

/-- Coordinate evaluation of `generalRegSchurSol`. -/
@[simp, grind =]
theorem generalRegSchurSol_apply (N : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin s) (Fin n) ℝ)
    (v : Fin m → ℝ) (b : Fin s → ℝ) (r : Fin m → ℝ) (i : Fin n) :
    generalRegSchurSol N A v b r i =
      let H := generalRegHessian N r
      let u0 := H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
      u0 i + (H⁻¹ *ᵥ (Aᵀ *ᵥ ((A * H⁻¹ * Aᵀ).pinv *ᵥ (b - A *ᵥ u0)))) i := by rfl

/-- Combined form `H⁻¹ *ᵥ (Nᵀ *ᵥ (R *ᵥ v) + Aᵀ *ᵥ y)` (`omitted-proofs.tex:103`). -/
theorem generalRegSchurSol_eq_add_mulVec (N : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin s) (Fin n) ℝ) (v : Fin m → ℝ) (b : Fin s → ℝ) (r : Fin m → ℝ) :
    let H := generalRegHessian N r
    let u0 := H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
    let y := (A * H⁻¹ * Aᵀ).pinv *ᵥ (b - A *ᵥ u0)
    generalRegSchurSol N A v b r = H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v) + Aᵀ *ᵥ y) := by
  dsimp only; rw [generalRegSchurSol_def, Matrix.mulVec_add]

/-- Weighted least-squares optimality of `generalRegSchurSol` (`omitted-proofs.tex:79-107`). -/
theorem general_reg_schur_solve {N : Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin s) (Fin n) ℝ}
    {v : Fin m → ℝ} {b : Fin s → ℝ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hN : Function.Injective N.mulVec) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let H := generalRegHessian N r
    let xStar := generalRegSchurSol N A v b r
    H.PosDef ∧ IsUnit H ∧ H.pinv = H⁻¹ ∧ A *ᵥ xStar = b ∧ ∀ x : Fin n → ℝ, A *ᵥ x = b →
      ∑ i : Fin m, r i * (N *ᵥ xStar - v) i ^ 2 ≤ ∑ i : Fin m, r i * (N *ᵥ x - v) i ^ 2 := by
  intro H xStar
  have hH : H.PosDef := by
    simpa only [H, generalRegHessian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posDef_diagonal_iff.mpr hr).conjTranspose_mul_mul_same hN
  have hH_unit : IsUnit H := hH.isUnit
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH_unit
  obtain ⟨x₀, hx₀⟩ := hb
  let u0 := H⁻¹ *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
  let y := (A * H⁻¹ * Aᵀ).pinv *ᵥ (b - A *ᵥ u0)
  have hAx : A *ᵥ xStar = b := by
    have hdiff : b - A *ᵥ u0 = A *ᵥ (x₀ - u0) := by rw [Matrix.mulVec_sub, hx₀]
    have hproj : A *ᵥ (H⁻¹ *ᵥ (Aᵀ *ᵥ y)) = b - A *ᵥ u0 := by
      calc A *ᵥ (H⁻¹ *ᵥ (Aᵀ *ᵥ y))
          = ((A * H⁻¹ * Aᵀ) * (A * H⁻¹ * Aᵀ).pinv) *ᵥ (A *ᵥ (x₀ - u0)) := by
              simp only [y, hdiff, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A *ᵥ (x₀ - u0) := Matrix.mul_mul_pinv_mul_mulVec_of_mem_range hH.inv A (x₀ - u0)
        _ = b - A *ᵥ u0 := hdiff.symm
    rw [show xStar = u0 + H⁻¹ *ᵥ (Aᵀ *ᵥ y) from generalRegSchurSol_def N A v b r,
      Matrix.mulVec_add, hproj, add_sub_cancel]
  refine ⟨hH, hH_unit, Matrix.IsUnit.pinv_eq_inv hH_unit, hAx, fun x hx ↦ ?_⟩
  let d := x - xStar
  have hAd : A *ᵥ d = 0 := by rw [Matrix.mulVec_sub, hx, hAx, sub_self]
  have hHx : H *ᵥ xStar = Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v) + Aᵀ *ᵥ y := by
    dsimp only [xStar]; rw [generalRegSchurSol_eq_add_mulVec N A v b r,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH_det, Matrix.one_mulVec]
  have horth : ∑ i : Fin m, r i * (N *ᵥ xStar - v) i * (N *ᵥ d) i = 0 := by
    have hdot : (N *ᵥ d) ⬝ᵥ (Matrix.diagonal r *ᵥ (N *ᵥ xStar - v)) =
        ∑ i : Fin m, r i * (N *ᵥ xStar - v) i * (N *ᵥ d) i := by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : Nᵀ *ᵥ (Matrix.diagonal r *ᵥ (N *ᵥ xStar - v)) = Aᵀ *ᵥ y := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← generalRegHessian_def, hHx, add_sub_cancel_left]
    rw [← hdot, dotProduct_mulVec_eq, hsub, ← dotProduct_mulVec_eq, hAd, zero_dotProduct]
  have hexp : ∑ i : Fin m, r i * (N *ᵥ x - v) i ^ 2 = (∑ i, r i * (N *ᵥ xStar - v) i ^ 2) +
      2 * (∑ i, r i * (N *ᵥ xStar - v) i * (N *ᵥ d) i) + ∑ i, r i * (N *ᵥ d) i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (N *ᵥ x - v) i = (N *ᵥ xStar - v) i + (N *ᵥ d) i by simp [d, Matrix.mulVec_sub]]; ring
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hr i).le (sq_nonneg ((N *ᵥ d) i))]

/-- Degenerate `N = 0` witness (`omitted-proofs.tex:88-104`): `(Nᵀ R N).pinv = 0` returns `0`,
violating `A *ᵥ x = b`, showing why `Function.Injective N.mulVec` is required. -/
theorem appendix_b_degenerate_N_witness :
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![0]
    let r : Fin 1 → ℝ := ![1]
    let H := generalRegHessian N r
    let u0 := H.pinv *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v))
    let y := (A * H.pinv * Aᵀ).pinv *ᵥ (b - A *ᵥ u0)
    let xPinv := H.pinv *ᵥ (Nᵀ *ᵥ (Matrix.diagonal r *ᵥ v) + Aᵀ *ᵥ y)
    (∀ i, 0 < r i) ∧ (∃ x : Fin 1 → ℝ, A *ᵥ x = b) ∧ ¬ Function.Injective N.mulVec ∧
      H = 0 ∧ H.pinv = 0 ∧ xPinv = 0 ∧ A *ᵥ xPinv ≠ b := by
  intro N A b v r H u0 y xPinv
  have hH : H = 0 := by simp [H, generalRegHessian_def, N]
  have hHp : H.pinv = 0 := by rw [hH, Matrix.pinv_zero]
  have hx : xPinv = 0 := by simp [xPinv, hHp]
  refine ⟨fun i ↦ by fin_cases i; norm_num [r],
    ⟨![1], by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct]⟩,
    fun h ↦ by have := congrFun (h (by simp [N] : N *ᵥ ![1] = N *ᵥ ![0])) 0; norm_num at this,
    hH, hHp, hx, fun h0 ↦ ?_⟩
  rw [hx, Matrix.mulVec_zero] at h0; have := congrFun h0 0; norm_num [b] at this

/-- Concrete `Fin 2` non-vacuity witness for Appendix B. -/
theorem general_reg_fin_two_witness :
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let v : Fin 2 → ℝ := 0
    let b : Fin 1 → ℝ := ![2]
    let r : Fin 2 → ℝ := ![1, 1]
    let xStar := generalRegSchurSol N A v b r
    (∀ i, 0 < r i) ∧ Function.Injective N.mulVec ∧ (∃ x : Fin 2 → ℝ, A *ᵥ x = b) ∧
      xStar = ![1, 1] ∧ A *ᵥ xStar = b ∧
      ∑ i : Fin 2, r i * (N *ᵥ xStar - v) i ^ 2 = 2 ∧ generalRegMinVal N A v b 2 = √2 := by
  intro N A v b r xStar
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hN : Function.Injective N.mulVec := fun _ _ h ↦ by simpa [N] using h
  have hb : ∃ x : Fin 2 → ℝ, A *ᵥ x = b :=
    ⟨![2, 0], by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hsolve := general_reg_schur_solve (v := v) hr hN hb
  have hH : generalRegHessian N r = 1 := by
    rw [generalRegHessian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, r]
  have hg : A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ = Matrix.of ![![2]] := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hgu : IsUnit (A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ) := by
    rw [hg, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]; norm_num
  have hgi : (A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [hg]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hxStar : xStar = ![1, 1] := by
    dsimp [xStar]; rw [generalRegSchurSol_def]
    simp only [hH, inv_one, Matrix.one_mulVec, v, Matrix.mulVec_zero, sub_zero, zero_add]
    rw [Matrix.IsUnit.pinv_eq_inv hgu, hgi]
    ext i; fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct]
  have hobj : ∑ i : Fin 2, r i * (N *ᵥ xStar - v) i ^ 2 = 2 := by
    rw [hxStar, Fin.sum_univ_two]; norm_num [N, v, r]
  refine ⟨hr, hN, hb, hxStar, hsolve.2.2.2.1, hobj, le_antisymm ?_ ?_⟩
  · refine (generalRegMinVal_le (N := N) (v := v) 2 hsolve.2.2.2.1).trans_eq ?_
    change lpNormVec 2 (N *ᵥ xStar - v) = √2
    rw [← Real.sqrt_sq (lpNormVec_nonneg 2 _), lpNormVec_two_sq_eq, hxStar, Fin.sum_univ_two]
    norm_num [N, v]
  · rw [generalRegMinVal_def]; refine le_csInf ⟨_, xStar, hsolve.2.2.2.1, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; change √2 ≤ lpNormVec 2 (N *ᵥ x - v)
    rw [← Real.sqrt_sq (lpNormVec_nonneg 2 _),
      show lpNormVec 2 (N *ᵥ x - v) ^ 2 = ∑ i : Fin 2, r i * (N *ᵥ x - v) i ^ 2 by
        rw [lpNormVec_two_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [r]]
    exact Real.sqrt_le_sqrt (hobj ▸ hsolve.2.2.2.2 x hx)

end AppendixB

/-! ### 2. Appendix C: Solving $\ell_q$ Regression for $1 < q < 2$ (`omitted-proofs.tex:109-168`) -/

section AppendixC

variable {d n : ℕ}

/-- Conjugate exponent properties for `1 < q < 2` with `p := q / (q - 1)`. -/
theorem dualExp_props {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    let p := q / (q - 1)
    2 < p ∧ 1 / p + 1 / q = 1 ∧ p / (p - 1) = q ∧ (p - 1) * q = p := by
  intro p
  have hq0 : 0 < q := by linarith
  have hq1p : 0 < q - 1 := sub_pos.mpr hq1
  refine ⟨by simp only [p]; rw [lt_div_iff₀ hq1p]; linarith,
    by simp only [p]; field_simp [hq0.ne', hq1p.ne']; ring,
    by simp only [p]; field_simp [hq0.ne', hq1p.ne']; ring,
    by simp only [p]; field_simp [hq0.ne', hq1p.ne']; ring⟩

/-- Weak duality for `ℓ_q` regression (`omitted-proofs.tex:119`). -/
theorem smallP_weak_duality {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq : 1 < q) {x : Fin n → ℝ} {y : Fin d → ℝ} (hx : A *ᵥ x = b)
    (hy : lpNormVec (q / (q - 1)) (Aᵀ *ᵥ y) ≤ 1) : b ⬝ᵥ y ≤ lpNormVec q x := by
  rw [← hx, dotProduct_mulVec_eq]
  exact (dotProduct_le_lpNormVec_mul hq x (Aᵀ *ᵥ y)).trans
    (mul_le_of_le_one_right (lpNormVec_nonneg q x) hy)

/-- Normalized weak duality for `ℓ_q` regression (`omitted-proofs.tex:126`). -/
theorem smallP_weak_duality_normalized {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq : 1 < q) {x : Fin n → ℝ} {y : Fin d → ℝ} (hx : A *ᵥ x = b) (hby : b ⬝ᵥ y = 1)
    (hy : Aᵀ *ᵥ y ≠ 0) : (lpNormVec (q / (q - 1)) (Aᵀ *ᵥ y))⁻¹ ≤ lpNormVec q x := by
  refine (inv_le_iff_one_le_mul₀' ((lpNormVec_pos_iff _ _).mpr hy)).mpr ?_
  calc (1 : ℝ) = (A *ᵥ x) ⬝ᵥ y := by rw [hx, hby]
    _ = x ⬝ᵥ (Aᵀ *ᵥ y) := dotProduct_mulVec_eq A x y
    _ ≤ lpNormVec (q / (q - 1)) (Aᵀ *ᵥ y) * lpNormVec q x := by
          rw [mul_comm]; exact dotProduct_le_lpNormVec_mul hq x (Aᵀ *ᵥ y)

/-- Any vector orthogonal to `ker A` lies in `range Aᵀ` via `(A * Aᵀ).pinv *ᵥ (A *ᵥ u)`. -/
theorem exists_transpose_mulVec_of_dotProduct_ker {A : Matrix (Fin d) (Fin n) ℝ}
    {u : Fin n → ℝ} (hu : ∀ h : Fin n → ℝ, A *ᵥ h = 0 → u ⬝ᵥ h = 0) :
    Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (A *ᵥ u)) = u := by
  let y : Fin d → ℝ := (A * Aᵀ).pinv *ᵥ (A *ᵥ u)
  have hA_diff : A *ᵥ (u - Aᵀ *ᵥ y) = 0 := by
    have hproj := Matrix.mul_mul_pinv_mul_mulVec_of_mem_range
      (Matrix.PosDef.one (n := Fin n) (R := ℝ)) A u
    simp only [Matrix.mul_one] at hproj
    rw [Matrix.mulVec_sub, show A *ᵥ (Aᵀ *ᵥ y) = ((A * Aᵀ) * (A * Aᵀ).pinv) *ᵥ (A *ᵥ u) by
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc], hproj, sub_self]
  have hdot : (u - Aᵀ *ᵥ y) ⬝ᵥ (u - Aᵀ *ᵥ y) = 0 := by
    rw [sub_dotProduct, hu _ hA_diff, dotProduct_mulVec_eq, Matrix.transpose_transpose,
      hA_diff, dotProduct_zero, sub_self]
  have hc := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
    (by simpa only [dotProduct, Pi.sub_apply, sq] using hdot)
  symm; ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hc i (Finset.mem_univ i)))

private lemma dotProduct_lpSqGrad_self {q : ℝ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin n)) :
    z.ofLp ⬝ᵥ (Convex.lpSqGrad q 0 z).ofLp = Convex.lpNorm (ENNReal.ofReal q) z ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hN : 0 < Convex.lpNorm (ENNReal.ofReal q) z :=
      (Convex.lpNorm_pos_iff (ENNReal.ofReal q) z).mpr hz
    have hsum : z.ofLp ⬝ᵥ (Convex.lpSqGrad q 0 z).ofLp =
        Convex.lpNorm (ENNReal.ofReal q) z ^ (2 - q) * ∑ i : Fin n, |z i| ^ q := by
      simp only [dotProduct, Convex.lpSqGrad_apply, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_ne (z i) 0 with hi | hi
      · simp [hi, Real.zero_rpow hq.ne']
      · rw [show z.ofLp i * (Convex.lpNorm (ENNReal.ofReal q) z ^ (2 - q) * |z i| ^ (q - 2) *
            z i) = Convex.lpNorm (ENNReal.ofReal q) z ^ (2 - q) * (|z i| ^ (q - 2) * z i ^ 2) by
              change z i * _ = _; ring,
          ← sq_abs (z i), ← Real.rpow_two |z i|, ← Real.rpow_add (abs_pos.mpr hi)]
        ring_nf
    rw [hsum, ← Convex.lpNorm_ofReal_rpow_eq_sum hq z, ← Real.rpow_add hN,
      show (2 - q) + q = 2 by ring, Real.rpow_two]

private lemma strong_duality_unit_ball {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq : 1 < q) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) (hb0 : b ≠ 0) :
    ∃ y : Fin d → ℝ, lpNormVec (q / (q - 1)) (Aᵀ *ᵥ y) ≤ 1 ∧ b ⬝ᵥ y = lpMinVal A b q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨xStar, hxStar_feas, hxStar_min, hxStar_val⟩ := exists_isMinOn_lpNormVec hq0 hb
  have hx_ne : xStar ≠ 0 := fun h0 ↦ hb0 (by simpa [h0] using hxStar_feas.symm)
  let zStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xStar
  have hnorm_eq : Convex.lpNorm (ENNReal.ofReal q) zStar = lpNormVec q xStar :=
    (lpNormVec_def q xStar).symm
  have hnorm_pos : 0 < lpNormVec q xStar := (lpNormVec_pos_iff q xStar).mpr hx_ne
  let g : Fin n → ℝ := (lpNormVec q xStar)⁻¹ • (Convex.lpSqGrad q 0 zStar).ofLp
  have hg_orth : ∀ h : Fin n → ℝ, A *ᵥ h = 0 → g ⬝ᵥ h = 0 := by
    intro h hh; let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 h
    have hmin0 : IsLocalMin (fun t : ℝ ↦ Convex.lpSqPotential q 0 (zStar + t • v)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have hle := hxStar_min (xStar + t • h)
          (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hh, smul_zero, add_zero, hxStar_feas])
        simp only [Convex.lpSqPotential_def, sub_zero, zero_smul, add_zero]
        rw [show zStar + t • v = WithLp.toLp 2 (xStar + t • h) by ext i; simp [zStar, v],
          hnorm_eq, ← lpNormVec_def]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lpNormVec_nonneg q _) hle 2)
          (by norm_num)
    have hcomp := (by simpa only [zero_smul, add_zero] using
      (Convex.hasGradientAt_lpSqPotential hq 0 zStar).hasFDerivAt :
      HasFDerivAt (Convex.lpSqPotential q 0) _ (zStar + (0 : ℝ) • v)).comp 0
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add zStar)
    have hΦ_deriv : HasDerivAt (fun t : ℝ ↦ Convex.lpSqPotential q 0 (zStar + t • v))
        ⟪Convex.lpSqGrad q 0 zStar, v⟫_ℝ 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
        InnerProductSpace.toDual_apply_apply] using hcomp.hasDerivAt
    have hdot0 : (Convex.lpSqGrad q 0 zStar).ofLp ⬝ᵥ h = 0 := by
      rw [← IsLocalMin.hasDerivAt_eq_zero hmin0 hΦ_deriv, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, mul_comm]
    simp only [g, smul_dotProduct, hdot0, smul_zero]
  let y : Fin d → ℝ := (A * Aᵀ).pinv *ᵥ (A *ᵥ g)
  have hy_eq : Aᵀ *ᵥ y = g := exists_transpose_mulVec_of_dotProduct_ker hg_orth
  have hy_norm : lpNormVec (q / (q - 1)) (Aᵀ *ᵥ y) = 1 := by
    rw [hy_eq]; dsimp only [g]
    rw [lpNormVec_smul (by rw [le_div_iff₀ (sub_pos.mpr hq)]; linarith),
      lpNormVec_def (q / (q - 1)), WithLp.toLp_ofLp, Convex.lpNorm_lpSqGrad hq, sub_zero, hnorm_eq,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  exact ⟨y, hy_norm.le, calc
    b ⬝ᵥ y = xStar ⬝ᵥ g := by rw [← hxStar_feas, dotProduct_mulVec_eq, hy_eq]
    _ = (lpNormVec q xStar)⁻¹ * (zStar.ofLp ⬝ᵥ (Convex.lpSqGrad q 0 zStar).ofLp) := by
          simp only [g, dotProduct_smul, smul_eq_mul]; rfl
    _ = lpMinVal A b q := by
          rw [dotProduct_lpSqGrad_self hq0 zStar, hnorm_eq, sq, ← mul_assoc,
            inv_mul_cancel₀ hnorm_pos.ne', one_mul, hxStar_val]⟩

/-- Strong duality for `ℓ_q` regression with `1 < q < 2` (`omitted-proofs.tex:119, 126`). -/
theorem smallP_strong_duality {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) (hb0 : b ≠ 0) :
    let p := q / (q - 1)
    2 < p ∧ (∃ y : Fin d → ℝ, lpNormVec p (Aᵀ *ᵥ y) ≤ 1 ∧ b ⬝ᵥ y = lpMinVal A b q) ∧
      (∃ y : Fin d → ℝ, b ⬝ᵥ y = 1 ∧ (lpNormVec p (Aᵀ *ᵥ y))⁻¹ = lpMinVal A b q) := by
  intro p
  obtain ⟨y₀, hy₀_norm, hy₀_val⟩ := strong_duality_unit_ball hq1 hb hb0
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec (by linarith : 0 < q) hb
  have hmin_pos : 0 < lpMinVal A b q :=
    hxStar_val ▸ (lpNormVec_pos_iff q xStar).mpr fun h0 ↦ hb0 (by simpa [h0] using hxStar_feas.symm)
  let y₁ : Fin d → ℝ := (lpMinVal A b q)⁻¹ • y₀
  have hAy_norm : lpNormVec p (Aᵀ *ᵥ y₀) = 1 := le_antisymm hy₀_norm <| by
    have h2 := dotProduct_le_lpNormVec_mul hq1 xStar (Aᵀ *ᵥ y₀)
    rw [show xStar ⬝ᵥ (Aᵀ *ᵥ y₀) = lpMinVal A b q by
      rw [← dotProduct_mulVec_eq, hxStar_feas, hy₀_val], hxStar_val] at h2
    exact le_of_mul_le_mul_left (by simpa using h2) hmin_pos
  have hp_gt := (dualExp_props hq1 hq2).1
  have hy₁_norm : lpNormVec p (Aᵀ *ᵥ y₁) = (lpMinVal A b q)⁻¹ := by
    rw [show Aᵀ *ᵥ y₁ = (lpMinVal A b q)⁻¹ • (Aᵀ *ᵥ y₀) from Matrix.mulVec_smul _ _ _,
      lpNormVec_smul (by linarith), abs_of_pos (inv_pos.mpr hmin_pos), hAy_norm, mul_one]
  exact ⟨hp_gt, ⟨y₀, hy₀_norm, hy₀_val⟩,
    ⟨y₁, by simp only [y₁, dotProduct_smul, smul_eq_mul, hy₀_val, inv_mul_cancel₀ hmin_pos.ne'],
      by rw [hy₁_norm, inv_inv]⟩⟩

/-- Exact characterization `min_{⟨b, y⟩ = 1} ‖Aᵀ y‖_p = (lpMinVal A b q)⁻¹`
(`omitted-proofs.tex:126`). -/
theorem smallP_dual_min_eq {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) (hb0 : b ≠ 0) :
    let p := q / (q - 1)
    let S := lpNormVec p '' {z : Fin n → ℝ | ∃ y : Fin d → ℝ, Aᵀ *ᵥ y = z ∧ b ⬝ᵥ y = 1}
    IsLeast S (lpMinVal A b q)⁻¹ ∧ sInf S = (lpMinVal A b q)⁻¹ := by
  intro p S
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec (by linarith : 0 < q) hb
  have hmin_pos : 0 < lpMinVal A b q :=
    hxStar_val ▸ (lpNormVec_pos_iff q xStar).mpr fun h0 ↦ hb0 (by simpa [h0] using hxStar_feas.symm)
  obtain ⟨_, _, ⟨y₁, hby₁, hy₁_inv⟩⟩ := smallP_strong_duality hq1 hq2 hb hb0
  have hleast : IsLeast S (lpMinVal A b q)⁻¹ := by
    refine ⟨⟨Aᵀ *ᵥ y₁, ⟨y₁, rfl, hby₁⟩, by rw [← hy₁_inv, inv_inv]⟩, ?_⟩
    rintro _ ⟨z, ⟨y, rfl, hby⟩, rfl⟩
    have hAy_ne : Aᵀ *ᵥ y ≠ 0 := fun h0 ↦ by
      have : b ⬝ᵥ y = 0 := by rw [← hxStar_feas, dotProduct_mulVec_eq, h0, dotProduct_zero]
      linarith
    have hweak := smallP_weak_duality_normalized hq1 hxStar_feas hby hAy_ne
    rw [hxStar_val] at hweak
    exact (inv_le_comm₀ ((lpNormVec_pos_iff p _).mpr hAy_ne) hmin_pos).mp hweak
  exact ⟨hleast, hleast.csInf_eq⟩

/-- Affine subspace reduction (`omitted-proofs.tex:126`): `{z | P *ᵥ z = 0 ∧ x₀ ⬝ᵥ z = 1} =
{Aᵀ *ᵥ y | b ⬝ᵥ y = 1}` for `P = 1 - Aᵀ * (A * Aᵀ).pinv * A` and `A *ᵥ x₀ = b`. -/
theorem smallP_affine_reduction {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : A *ᵥ x₀ = b) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - Aᵀ * (A * Aᵀ).pinv * A
    {z : Fin n → ℝ | P *ᵥ z = 0 ∧ x₀ ⬝ᵥ z = 1} =
      {z : Fin n → ℝ | ∃ y : Fin d → ℝ, Aᵀ *ᵥ y = z ∧ b ⬝ᵥ y = 1} := by
  intro P; ext z; constructor
  · rintro ⟨hPz, hx0z⟩
    have hz_eq : Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (A *ᵥ z)) = z :=
      (sub_eq_zero.mp (by simpa only [P, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mul_assoc, Matrix.mulVec_mulVec] using hPz)).symm
    refine ⟨(A * Aᵀ).pinv *ᵥ (A *ᵥ z), hz_eq, ?_⟩
    rw [← hz_eq, ← dotProduct_mulVec_eq, hx₀] at hx0z; exact hx0z
  · rintro ⟨y, rfl, hby⟩
    refine ⟨?_, by rw [← dotProduct_mulVec_eq, hx₀, hby]⟩
    have hproj : Aᵀ * (A * Aᵀ).pinv * (A * Aᵀ) = Aᵀ := by
      have h1 := Matrix.transpose_mul_self_mul_pinv_mul_transpose Aᵀ
      have hpinvT : (A * Aᵀ).pinvᵀ = (A * Aᵀ).pinv := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose] using (Matrix.pinv_conjTranspose (A * Aᵀ)).symm
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hpinvT,
        Matrix.mul_assoc] using congrArg Matrix.transpose h1
    calc P *ᵥ (Aᵀ *ᵥ y) = Aᵀ *ᵥ y - (Aᵀ * (A * Aᵀ).pinv * (A * Aᵀ)) *ᵥ y := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            Matrix.mul_assoc]
      _ = 0 := by rw [hproj, sub_self]

/-- Matrix-constraint form of `smallP_affine_reduction` reducing
`min_{⟨b, y⟩ = 1} ‖Aᵀ y‖_p` to `min_{Cz = e} ‖z‖_p` (`omitted-proofs.tex:126`). -/
theorem smallP_affine_reduction_lpMinVal {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : A *ᵥ x₀ = b) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hb0 : b ≠ 0) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - Aᵀ * (A * Aᵀ).pinv * A
    let C : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of (Fin.snoc (fun i j ↦ P i j) x₀)
    let e : Fin (n + 1) → ℝ := Fin.snoc (0 : Fin n → ℝ) (1 : ℝ)
    let p := q / (q - 1)
    2 < p ∧ (∀ z : Fin n → ℝ, C *ᵥ z = e ↔ P *ᵥ z = 0 ∧ x₀ ⬝ᵥ z = 1) ∧
      lpMinVal C e p = (lpMinVal A b q)⁻¹ := by
  intro P C e p
  have hC_iff : ∀ z : Fin n → ℝ, C *ᵥ z = e ↔ P *ᵥ z = 0 ∧ x₀ ⬝ᵥ z = 1 := by
    intro z; rw [funext_iff, Fin.forall_fin_succ']
    have hrow : ∀ i : Fin n, (C *ᵥ z) i.castSucc = (P *ᵥ z) i := fun i ↦ by
      simp [C, Matrix.mulVec, dotProduct]
    have hlast : (C *ᵥ z) (Fin.last n) = x₀ ⬝ᵥ z := by simp [C, Matrix.mulVec, dotProduct]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have hi := h1 i; rw [hrow i] at hi; simpa [e] using hi
    · rw [← hlast, h2]; simp [e]
    · have hi := congrFun h1 i; rw [hrow i]; simpa [e] using hi
    · rw [hlast, h2]; simp [e]
  have hset : {z : Fin n → ℝ | C *ᵥ z = e} =
      {z : Fin n → ℝ | ∃ y : Fin d → ℝ, Aᵀ *ᵥ y = z ∧ b ⬝ᵥ y = 1} := by
    rw [show {z : Fin n → ℝ | C *ᵥ z = e} = {z : Fin n → ℝ | P *ᵥ z = 0 ∧ x₀ ⬝ᵥ z = 1} from
      Set.ext hC_iff]
    exact smallP_affine_reduction hx₀
  refine ⟨(dualExp_props hq1 hq2).1, hC_iff, ?_⟩
  rw [lpMinVal_def, hset]; exact (smallP_dual_min_eq hq1 hq2 ⟨x₀, hx₀⟩ hb0).2

/-- Exact primal recovery from dual gradient optimality (`omitted-proofs.tex:130-157`). -/
theorem smallP_exact_primal_recovery {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {q lam : ℝ} (hq : 1 < q) {y : Fin d → ℝ}
    (hgrad : A *ᵥ vecSignedPow (q / (q - 1)) (Aᵀ *ᵥ y) = lam • b)
    (hby : 0 < b ⬝ᵥ y) (hAy : Aᵀ *ᵥ y ≠ 0) :
    let p := q / (q - 1)
    let x := ((b ⬝ᵥ y) / lpNormVec p (Aᵀ *ᵥ y) ^ p) • vecSignedPow p (Aᵀ *ᵥ y)
    lpNormVec p (Aᵀ *ᵥ y) ^ p = lam * (b ⬝ᵥ y) ∧ A *ᵥ x = b ∧
      lpNormVec q x = (b ⬝ᵥ y) / lpNormVec p (Aᵀ *ᵥ y) ∧ lpNormVec q x = lpMinVal A b q := by
  intro p x
  have hq0 : 0 < q := by linarith
  have hq1p : 0 < q - 1 := sub_pos.mpr hq
  have hp_gt1 : 1 < p := by simp only [p]; rw [one_lt_div hq1p]; linarith
  have hp0 : 0 < p := by linarith
  have hp_norm_pos : 0 < lpNormVec p (Aᵀ *ᵥ y) := (lpNormVec_pos_iff p _).mpr hAy
  have hp_pow_pos : 0 < lpNormVec p (Aᵀ *ᵥ y) ^ p := Real.rpow_pos_of_pos hp_norm_pos p
  have hnorm_p : lpNormVec p (Aᵀ *ᵥ y) ^ p = lam * (b ⬝ᵥ y) := by
    have hdot_u : (Aᵀ *ᵥ y) ⬝ᵥ vecSignedPow p (Aᵀ *ᵥ y) = lpNormVec p (Aᵀ *ᵥ y) ^ p := by
      rw [lpNormVec_rpow_eq_sum hp0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecSignedPow_apply]; rcases eq_or_ne ((Aᵀ *ᵥ y) i) 0 with h0 | hne
      · simp [h0, hp0.ne']
      · rw [show (Aᵀ *ᵥ y) i * (|(Aᵀ *ᵥ y) i| ^ (p - 2) * (Aᵀ *ᵥ y) i) =
            |(Aᵀ *ᵥ y) i| ^ (p - 2) * (Aᵀ *ᵥ y) i ^ 2 by ring, ← sq_abs,
          ← Real.rpow_two |((Aᵀ *ᵥ y) i)|, ← Real.rpow_add (abs_pos.mpr hne)]
        ring_nf
    calc lpNormVec p (Aᵀ *ᵥ y) ^ p = (Aᵀ *ᵥ y) ⬝ᵥ vecSignedPow p (Aᵀ *ᵥ y) := hdot_u.symm
      _ = (A *ᵥ vecSignedPow p (Aᵀ *ᵥ y)) ⬝ᵥ y := by
            rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]
      _ = lam * (b ⬝ᵥ y) := by rw [hgrad, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hnorm_p; linarith
  have hAx : A *ᵥ x = b := by
    have hc : (b ⬝ᵥ y) / lpNormVec p (Aᵀ *ᵥ y) ^ p = lam⁻¹ := by
      rw [hnorm_p]; field_simp [hby.ne', hlam_ne]
    dsimp only [x]; rw [hc, Matrix.mulVec_smul, hgrad, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  have hq_norm : lpNormVec q x = (b ⬝ᵥ y) / lpNormVec p (Aᵀ *ᵥ y) := by
    have hpq_mul : (p - 1) * q = p := by simp only [p]; field_simp [hq0.ne', hq1p.ne']; ring
    have hsp_norm : lpNormVec q (vecSignedPow p (Aᵀ *ᵥ y)) = lpNormVec p (Aᵀ *ᵥ y) ^ (p - 1) := by
      rw [lpNormVec_eq_sum hq0]
      have hsum : ∑ i : Fin n, |vecSignedPow p (Aᵀ *ᵥ y) i| ^ q = lpNormVec p (Aᵀ *ᵥ y) ^ p := by
        rw [lpNormVec_rpow_eq_sum hp0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecSignedPow_apply, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
        rcases eq_or_ne ((Aᵀ *ᵥ y) i) 0 with h0 | hne
        · simp [h0, hq0.ne', hp0.ne']
        · rw [← Real.rpow_add_one (abs_pos.mpr hne).ne' (p - 2),
            show p - 2 + 1 = p - 1 by ring, ← Real.rpow_mul (abs_nonneg _), hpq_mul]
      rw [hsum, ← Real.rpow_mul hp_norm_pos.le, mul_one_div,
        show p / q = p - 1 by conv_lhs => rw [← hpq_mul]; exact mul_div_cancel_right₀ _ hq0.ne']
    have hpow_split : lpNormVec p (Aᵀ *ᵥ y) ^ p =
        lpNormVec p (Aᵀ *ᵥ y) ^ (p - 1) * lpNormVec p (Aᵀ *ᵥ y) := by
      rw [← Real.rpow_add_one hp_norm_pos.ne' (p - 1), sub_add_cancel]
    dsimp only [x]
    rw [lpNormVec_smul hq.le, abs_of_pos (div_pos hby hp_pow_pos), hsp_norm, hpow_split]
    field_simp [(Real.rpow_pos_of_pos hp_norm_pos (p - 1)).ne', hp_norm_pos.ne']
  refine ⟨hnorm_p, hAx, hq_norm, le_antisymm ?_ (lpMinVal_le q hAx)⟩
  rw [lpMinVal_def]; refine le_csInf ⟨_, x, hAx, rfl⟩ ?_; rintro _ ⟨x', hx', rfl⟩
  let y' := (lpNormVec p (Aᵀ *ᵥ y))⁻¹ • y
  have hy' : lpNormVec p (Aᵀ *ᵥ y') ≤ 1 := by
    rw [show Aᵀ *ᵥ y' = (lpNormVec p (Aᵀ *ᵥ y))⁻¹ • (Aᵀ *ᵥ y) from Matrix.mulVec_smul _ _ _,
      lpNormVec_smul hp_gt1.le, abs_of_pos (inv_pos.mpr hp_norm_pos),
      inv_mul_cancel₀ hp_norm_pos.ne']
  have hweak := smallP_weak_duality hq hx' hy'
  rw [show b ⬝ᵥ y' = lpNormVec q x by
    simp only [y', dotProduct_smul, smul_eq_mul, hq_norm, div_eq_mul_inv, mul_comm]] at hweak
  exact hweak

/-- Residual projection correction `x + Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x))`
(`omitted-proofs.tex:161`). -/
noncomputable def smallPResidualCorr (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := x + Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x))

/-- Definitional formula for `smallPResidualCorr`. -/
theorem smallPResidualCorr_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (x : Fin n → ℝ) :
    smallPResidualCorr A b x = x + Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x)) := by rfl

/-- Coordinate evaluation of `smallPResidualCorr`. -/
@[simp, grind =]
theorem smallPResidualCorr_apply (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    smallPResidualCorr A b x i = x i + (Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x))) i := by rfl

/-- Feasibility and norm bound for the residual correction (`omitted-proofs.tex:161-163`). -/
theorem smallP_residual_correction {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (x : Fin n → ℝ) (hb : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b) :
    A *ᵥ smallPResidualCorr A b x = b ∧
      lpNormVec q (smallPResidualCorr A b x) ≤
        lpNormVec q x + lpNormVec q (Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x))) := by
  obtain ⟨x₀, hx₀⟩ := hb
  have hdiff : b - A *ᵥ x = A *ᵥ (x₀ - x) := by rw [Matrix.mulVec_sub, hx₀]
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hproj : A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x))) = b - A *ᵥ x := by
    calc A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ).pinv *ᵥ (b - A *ᵥ x)))
        = ((A * I * Aᵀ) * (A * I * Aᵀ).pinv) *ᵥ (A *ᵥ (x₀ - x)) := by
            simp only [I, hdiff, Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = A *ᵥ (x₀ - x) := Matrix.mul_mul_pinv_mul_mulVec_of_mem_range Matrix.PosDef.one A (x₀ - x)
      _ = b - A *ᵥ x := hdiff.symm
  exact ⟨by rw [smallPResidualCorr_def, Matrix.mulVec_add, hproj, add_sub_cancel],
    lpNormVec_add_le hq x _⟩

/-- Concrete `Fin 2` non-vacuity witness for Appendix C. -/
theorem smallP_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : Fin 1 → ℝ := ![2]
    let y : Fin 1 → ℝ := ![1]
    let q : ℝ := 3 / 2
    let p := q / (q - 1)
    let x := ((b ⬝ᵥ y) / lpNormVec p (Aᵀ *ᵥ y) ^ p) • vecSignedPow p (Aᵀ *ᵥ y)
    1 < q ∧ q < 2 ∧ 2 < p ∧ b ≠ 0 ∧ Aᵀ *ᵥ y ≠ 0 ∧ 0 < b ⬝ᵥ y ∧
      A *ᵥ vecSignedPow p (Aᵀ *ᵥ y) = (1 : ℝ) • b ∧
      x = ![1, 1] ∧ A *ᵥ x = b ∧ lpNormVec q x = lpMinVal A b q := by
  intro A b y q p x
  have hq1 : 1 < q := by norm_num [q]
  have hq2 : q < 2 := by norm_num [q]
  have hp_eq : p = 3 := by norm_num [p, q]
  have hAy : Aᵀ *ᵥ y = ![1, 1] := by ext i; fin_cases i <;> simp [A, y, Matrix.mulVec, dotProduct]
  have hAy_ne : Aᵀ *ᵥ y ≠ 0 := fun h ↦ by
    have := congrFun h 0; rw [hAy] at this; norm_num at this
  have hby : b ⬝ᵥ y = 2 := by simp [b, y, dotProduct]
  have hsp : vecSignedPow p (Aᵀ *ᵥ y) = ![1, 1] := by
    rw [hp_eq, hAy]; ext i; fin_cases i <;> simp [vecSignedPow_apply]
  have hgrad : A *ᵥ vecSignedPow p (Aᵀ *ᵥ y) = (1 : ℝ) • b := by
    rw [hsp]; ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct]; norm_num
  have hnorm_p : lpNormVec p (Aᵀ *ᵥ y) ^ p = 2 := by
    rw [hp_eq, lpNormVec_rpow_eq_sum (by norm_num), hAy, Fin.sum_univ_two]; norm_num
  have hx_eq : x = ![1, 1] := by
    simp only [x, hby, hnorm_p, hsp]; ext i; fin_cases i <;> norm_num
  have hrec := smallP_exact_primal_recovery hq1 hgrad (by linarith) hAy_ne
  exact ⟨hq1, hq2, by linarith, fun h ↦ by have := congrFun h 0; norm_num [b] at this,
    hAy_ne, by linarith, hgrad, hx_eq, hrec.2.1, hrec.2.2.2⟩

end AppendixC

end Papers.arxiv_2510_01729
