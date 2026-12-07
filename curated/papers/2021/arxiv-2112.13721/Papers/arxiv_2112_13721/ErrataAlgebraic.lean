module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.QuadraticGroup
public import PaperLib.Geometry.Lie.ScaledCayley
public import Papers.arxiv_2112_13721.LiePoisson

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Algebraic & Retraction Errata Witnesses for `arXiv:2112.13721`

Formal disproofs and sharp positive repair theorems for algebraic/retraction errata in
`arXiv:2112.13721`:
(0) quadratic group condition `gᴴ * J * g = J` vs. printed `Jᴴ * g * J = g`
(`preliminaries.tex:31`);
(1) reductivity vs. `†`-closure (`preliminaries.tex:72`);
(2) missing inverse in right-trivialization (`preliminaries.tex:22`);
(3) unconditional Cayley/implicit step on non-compact groups (`rk_cayley.tex:12`,
`numerics.tex:156`).

## Main declarations

* **Quadratic group definition (`preliminaries.tex:31`)**:
  `erratum_quadratic_group_printed_mismatch`, `erratum_quadratic_group_iff_repaired`.
* **Erratum 1**: `erratum1_coadjoint_not_in_algebra`,
  `erratum1_quadraticLieSubalgebra_conjTranspose_mul_equiv_so`,
  `erratum1_coadjointStarProj_eq_lie_iff`.
* **Erratum 2**: `erratum2_dScaledCayley_ne_ad_dScaledCayleyInv_neg`,
  `erratum2_dScaledCayley_eq_ad_dScaledCayley_neg`,
  `erratum2_dScaledCayley_eq_ad_dScaledCayley_neg_of_mem_so`.
* **Erratum 3**: `erratum3_sp_two_cayley_not_unit`, `erratum3_implicit_step_no_solution`,
  `erratum3_so_unconditional_step_and_cayley`, `erratum3_quadratic_step_of_norm_lt_two`.

## Source correspondence

* `preliminaries.tex`: lines 22, 31--34, 72.
* `rk_cayley.tex`: lines 12, 79--87.
* `numerics.tex`: line 156.

## Formalization notes

All algebraic and retraction errata in `arXiv:2112.13721` are witnessed and
repaired in this module (together with `CayleySDIRK.erratum_rem_averaging_cotangent_typo` for
`rk_cayley.tex:165`).
-/

public section

namespace Papers.arxiv_2112_13721

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma transpose_real_smul_ea {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A)ᵀ = r • Aᵀ := by
  ext i j; simp

/-! ### Quadratic Matrix Lie Group Definition (`preliminaries.tex:31`) -/

section ErratumQuadraticDef

/-- **Disproof of `preliminaries.tex:31` (`Jᴴ * g * J = g`)**:
The printed relation `Jᴴ * g * J = g` disagrees with the quadratic Lie group condition
`gᴴ * J * g = J` (and with the tangent condition `J * ξ + ξᴴ * J = 0` at `preliminaries.tex:33`):
1. For `J = 1` on `ℝ²`, `2 • 1 ∉ O(2)` even though `1ᴴ * (2 • 1) * 1 = 2 • 1`.
2. For `J = Matrix.J (Fin 1) ℝ`, `g = diag(2, 1/2) ∈ Sp(2, ℝ)` satisfies `gᴴ * J * g = J`, yet
   `Jᴴ * g * J = diag(1/2, 2) ≠ g`.
3. For `ξ = diag(1, -1) ∈ sp(1, ℝ)`, `J * ξ + ξᴴ * J = 0`, yet differentiating
   `Jᴴ * g(t) * J = g(t)` would give `Jᴴ * ξ * J = ξ`, whereas `Jᴴ * ξ * J = -ξ ≠ ξ`. -/
theorem erratum_quadratic_group_printed_mismatch :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gO : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Jsp : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.J (Fin 1) ℝ
    let gSp : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ 2) (fun _ ↦ 1 / 2))
    let ξSp : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
    (I₂ᴴ * gO * I₂ = gO ∧ gO ∉ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      (gSp ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧ gSpᴴ * Jsp * gSp = Jsp ∧
        Jspᴴ * gSp * Jsp ≠ gSp) ∧
      (ξSp ∈ LieAlgebra.Symplectic.sp (Fin 1) ℝ ∧ Jsp * ξSp + ξSpᴴ * Jsp = 0 ∧
        Jspᴴ * ξSp * Jsp ≠ ξSp) := by
  intro I₂ gO Jsp gSp ξSp
  have hO_not : gO ∉ Matrix.orthogonalGroup (Fin 2) ℝ := fun hmem ↦ by
    rw [Matrix.mem_orthogonalGroup_iff] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp only [gO, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two] at h00
    norm_num at h00
  have hSp_mem : gSp ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [SymplecticGroup.mem_iff]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [gSp, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hSp_quad : gSpᴴ * Jsp * gSp = Jsp := by
    rw [conjTransposeRealEqTranspose]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Jsp, gSp, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hSp_ne : Jspᴴ * gSp * Jsp ≠ gSp := fun heq ↦ by
    have h00 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inl 0)
    simp [Jsp, gSp, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type] at h00
    norm_num at h00
  have hξ_sp : ξSp ∈ LieAlgebra.Symplectic.sp (Fin 1) ℝ := by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp [ξSp, Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hξ_alg : Jsp * ξSp + ξSpᴴ * Jsp = 0 :=
    (mem_quadraticLieSubalgebra).mp (mem_quadraticLieSubalgebra_J_iff_sp.mpr hξ_sp)
  have hξ_ne : Jspᴴ * ξSp * Jsp ≠ ξSp := fun heq ↦ by
    have h00 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inl 0)
    simp [Jsp, ξSp, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type] at h00
    norm_num at h00
  refine ⟨⟨?_, hO_not⟩, ⟨hSp_mem, hSp_quad, hSp_ne⟩, ⟨hξ_sp, hξ_alg, hξ_ne⟩⟩
  simp [I₂]

/-- **Sharp Positive Repair (`preliminaries.tex:31, 34`)**: With the defining condition
`gᴴ * J * g = J` (`Matrix.quadraticSubgroup J`), `J = 1` over `ℝ` recovers `O(n)` and
`J = Matrix.J l ℝ` recovers `Sp(2l, ℝ)`. -/
theorem erratum_quadratic_group_iff_repaired :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ),
      g ∈ quadraticSubgroup (1 : Matrix n n ℝ) ↔ (g : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ) ∧
    (∀ {l : Type*} [Fintype l] [DecidableEq l] (g : GL (l ⊕ l) ℝ),
      g ∈ quadraticSubgroup (Matrix.J l ℝ) ↔
        (g : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ Matrix.symplecticGroup l ℝ) :=
  ⟨fun g ↦ mem_quadraticSubgroup_one_iff_orthogonalGroup (g := g),
   fun g ↦ mem_quadraticSubgroup_J_iff_symplecticGroup (g := g)⟩

end ErratumQuadraticDef

/-! ### Erratum 1: Reductivity vs. Conjugate-Transpose Closure (`preliminaries.tex:72`) -/

section Erratum1

/-- **Disproof of Erratum 1 (`preliminaries.tex:72`)**: Even for a quadratic Lie subalgebra
`g_J = Matrix.quadraticLieSubalgebra J` on `Fin 3` over `ℝ` (which is isomorphic to the simple
compact Lie algebra `so(3)`, hence reductive), `g_J` need not be closed under conjugate transpose,
`⁅ξᴴ, μ⁆` can escape `g_J`, and the true Frobenius coadjoint `coadjointStarProj g_J ξ μ` does
not equal `⁅ξᴴ, μ⁆`. -/
theorem erratum1_coadjoint_not_in_algebra :
    ∃ (J ξ μ : Matrix (Fin 3) (Fin 3) ℝ),
      ¬ IsConjTransposeClosed
          ((quadraticLieSubalgebra J : LieSubalgebra ℝ _) : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ξ ∈ quadraticLieSubalgebra J ∧ μ ∈ quadraticLieSubalgebra J ∧
        ⁅ξᴴ, μ⁆ ∉ quadraticLieSubalgebra J ∧
        coadjointStarProj (quadraticLieSubalgebra J) ξ μ ≠ ⁅ξᴴ, μ⁆ := by
  obtain ⟨J, ξ, μ, hct, hξ, hμ, hnot⟩ := exists_not_isConjTransposeClosed_quadraticLieSubalgebra
  exact ⟨J, ξ, μ, hct, hξ, hμ, hnot, fun heq ↦ hnot (heq ▸ coadjointStarProj_mem _ ξ μ)⟩

private noncomputable def quadraticCongruenceEquivSo {n : Type*} [Fintype n] [DecidableEq n]
    (D : GL n ℝ) :
    quadraticLieSubalgebra ((D : Matrix n n ℝ)ᵀ * (D : Matrix n n ℝ)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so n ℝ where
  toFun ξ := ⟨(D : Matrix n n ℝ) * (ξ : Matrix n n ℝ) * ((D⁻¹ : GL n ℝ) : Matrix n n ℝ), by
    let G : Matrix n n ℝ := (D : Matrix n n ℝ)
    let Ginv : Matrix n n ℝ := ((D⁻¹ : GL n ℝ) : Matrix n n ℝ)
    have hGG : G * Ginv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hGtGt : Ginvᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
    have hmem : (Gᵀ * G) * ξ.1 + ξ.1ᵀ * (Gᵀ * G) = 0 := by
      simpa [conjTransposeRealEqTranspose, G] using mem_quadraticLieSubalgebra.mp ξ.2
    have hmul := congrArg (fun M ↦ Ginvᵀ * M * Ginv) hmem
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at hmul
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul]
    refine eq_neg_of_add_eq_zero_left ?_
    change Ginvᵀ * (ξ.1ᵀ * Gᵀ) + G * ξ.1 * Ginv = 0
    calc Ginvᵀ * (ξ.1ᵀ * Gᵀ) + G * ξ.1 * Ginv
        = Ginvᵀ * (ξ.1ᵀ * (Gᵀ * G)) * Ginv + (Ginvᵀ * Gᵀ) * (G * ξ.1) * Ginv := by
          rw [hGtGt, Matrix.one_mul]; simp only [Matrix.mul_assoc, hGG, Matrix.mul_one]
      _ = Ginvᵀ * (Gᵀ * G * ξ.1) * Ginv + Ginvᵀ * (ξ.1ᵀ * (Gᵀ * G)) * Ginv := by
          simp only [Matrix.mul_assoc]; rw [add_comm]
      _ = 0 := hmul⟩
  map_add' _ _ := Subtype.ext (by
    change (D : Matrix n n ℝ) * (_ + _) * _ = _; simp only [Matrix.mul_add, Matrix.add_mul]; rfl)
  map_smul' r _ := Subtype.ext (by
    change (D : Matrix n n ℝ) * (r • _) * _ = _; simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl)
  map_lie' {a b} := Subtype.ext (by
    let G : Matrix n n ℝ := (D : Matrix n n ℝ)
    let Ginv : Matrix n n ℝ := ((D⁻¹ : GL n ℝ) : Matrix n n ℝ)
    have hGinvG : Ginv * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hbr : ∀ X Y : Matrix n n ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    change G * ⁅a.1, b.1⁆ * Ginv = ⁅G * a.1 * Ginv, G * b.1 * Ginv⁆
    rw [hbr, hbr]
    calc G * (a.1 * b.1 - b.1 * a.1) * Ginv
        = G * a.1 * (Ginv * G) * b.1 * Ginv - G * b.1 * (Ginv * G) * a.1 * Ginv := by
          rw [hGinvG]; noncomm_ring
      _ = (G * a.1 * Ginv) * (G * b.1 * Ginv) - (G * b.1 * Ginv) * (G * a.1 * Ginv) := by
          simp only [Matrix.mul_assoc])
  invFun η := ⟨((D⁻¹ : GL n ℝ) : Matrix n n ℝ) * (η : Matrix n n ℝ) * (D : Matrix n n ℝ), by
    let G : Matrix n n ℝ := (D : Matrix n n ℝ)
    let Ginv : Matrix n n ℝ := ((D⁻¹ : GL n ℝ) : Matrix n n ℝ)
    have hGG : G * Ginv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hGtGinvt : Ginvᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
    rw [mem_quadraticLieSubalgebra, conjTransposeRealEqTranspose,
      Matrix.transpose_mul, Matrix.transpose_mul, (LieAlgebra.Orthogonal.mem_so _ _ _).mp η.2]
    change Gᵀ * G * (Ginv * η.1 * G) + Gᵀ * (-η.1 * Ginvᵀ) * (Gᵀ * G) = 0
    calc Gᵀ * G * (Ginv * η.1 * G) + Gᵀ * (-η.1 * Ginvᵀ) * (Gᵀ * G)
        = Gᵀ * (G * Ginv) * η.1 * G - Gᵀ * η.1 * (Ginvᵀ * Gᵀ) * G := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hGG, hGtGinvt, Matrix.mul_one, Matrix.mul_one, sub_self]⟩
  left_inv a := Subtype.ext (by
    have hGinvG : ((D⁻¹ : GL n ℝ) : Matrix n n ℝ) * (D : Matrix n n ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    change ((D⁻¹ : GL n ℝ) : Matrix n n ℝ) * ((D : Matrix n n ℝ) * a.1 *
      ((D⁻¹ : GL n ℝ) : Matrix n n ℝ)) * (D : Matrix n n ℝ) = a.1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGinvG, Matrix.mul_one, ← Matrix.mul_assoc,
      hGinvG, Matrix.one_mul])
  right_inv η := Subtype.ext (by
    have hGG : (D : Matrix n n ℝ) * ((D⁻¹ : GL n ℝ) : Matrix n n ℝ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change (D : Matrix n n ℝ) * (((D⁻¹ : GL n ℝ) : Matrix n n ℝ) * η.1 *
      (D : Matrix n n ℝ)) * ((D⁻¹ : GL n ℝ) : Matrix n n ℝ) = η.1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGG, Matrix.mul_one, ← Matrix.mul_assoc,
      hGG, Matrix.one_mul])

/-- **Sharp Positive Repair 1a**: For `J = diag(1, 4, 1) = Dᵀ * D` with `D = diag(1, 2, 1)`,
`Matrix.quadraticLieSubalgebra J` is explicitly Lie-isomorphic to the simple compact Lie algebra
`so(3)` (hence genuinely reductive), even though it fails conjugate-transpose closure and
`coadjointStarProj (quadraticLieSubalgebra J) ξ μ ≠ ⁅ξᴴ, μ⁆`. -/
theorem erratum1_quadraticLieSubalgebra_conjTranspose_mul_equiv_so :
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i.1 = 1 then 4 else 1) else 0
    Nonempty (quadraticLieSubalgebra J ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      ¬ IsConjTransposeClosed
          ((quadraticLieSubalgebra J : LieSubalgebra ℝ _) : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ∃ ξ ∈ quadraticLieSubalgebra J, ∃ μ ∈ quadraticLieSubalgebra J,
        coadjointStarProj (quadraticLieSubalgebra J) ξ μ ≠ ⁅ξᴴ, μ⁆ := by
  let D : GL (Fin 3) ℝ :=
    ⟨Matrix.of fun i j ↦ if i = j then (if i.1 = 1 then 2 else 1) else 0,
     Matrix.of fun i j ↦ if i = j then (if i.1 = 1 then 1 / 2 else 1) else 0,
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i.1 = 1 then 4 else 1) else 0
  have hJ : (D : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (D : Matrix (Fin 3) (Fin 3) ℝ) = J := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, J, Matrix.mul_apply, Function.swap]; norm_num
  let ξ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 4 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  let μ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 2 then 1 else if i.1 = 2 ∧ j.1 = 1 then -4 else 0
  have hξ : ξ ∈ quadraticLieSubalgebra J := by
    rw [mem_quadraticLieSubalgebra]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, J, ξ, Function.swap]
  have hμ : μ ∈ quadraticLieSubalgebra J := by
    rw [mem_quadraticLieSubalgebra]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, J, μ, Function.swap]
  have hiso : Nonempty (quadraticLieSubalgebra J ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ) := by rw [← hJ]; exact ⟨quadraticCongruenceEquivSo D⟩
  refine ⟨hiso, fun hct ↦ ?_, ξ, hξ, μ, hμ, fun heq ↦ ?_⟩
  · have h1 := SetLike.mem_coe.mp (hct hξ); rw [mem_quadraticLieSubalgebra] at h1
    have h01 := congrFun (congrFun h1 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, ξ] at h01; norm_num at h01
  · have h0 : ⁅ξᴴ, μ⁆ ∈ quadraticLieSubalgebra J := heq ▸ coadjointStarProj_mem _ ξ μ
    rw [mem_quadraticLieSubalgebra] at h0; have h02 := congrFun (congrFun h0 0) 2
    have hbr : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    simp only [Matrix.add_apply, hbr, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, J, ξ, μ] at h02; norm_num at h02

/-- **Sharp Positive Repair 1b**: For any real matrix Lie subalgebra `g`, the projected
Frobenius coadjoint operator `Matrix.coadjointStarProj g ξ μ` agrees with `⁅ξᴴ, μ⁆` for all
`ξ, μ ∈ g` if and only if `⁅ξᴴ, μ⁆ ∈ g` for all `ξ, μ ∈ g`. -/
theorem erratum1_coadjointStarProj_eq_lie_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (g : LieSubalgebra ℝ (Matrix n n 𝕜)) :
    (∀ ξ ∈ g, ∀ μ ∈ g, coadjointStarProj g ξ μ = ⁅ξᴴ, μ⁆) ↔
      (∀ ξ ∈ g, ∀ μ ∈ g, ⁅ξᴴ, μ⁆ ∈ g) := by
  refine ⟨fun h ξ hξ μ hμ ↦ h ξ hξ μ hμ ▸ coadjointStarProj_mem g ξ μ,
    fun h ξ hξ μ hμ ↦ ?_⟩
  rw [coadjointStarProj_def, (frobeniusProj_eq_self_iff g).mpr (h ξ hξ μ hμ)]

end Erratum1

/-! ### Erratum 2: Right-Trivialization Adjoint Formula (`preliminaries.tex:22`) -/

section Erratum2

/-- **Disproof of Erratum 2 (`preliminaries.tex:22`)**: Taking `ξ = η = [[0, 2], [-2, 0]] ∈ so(2)`,
one has `dScaledCayley ξ η = (1 / 2 : ℝ) • η`, whereas
`Ad_{cay(ξ)}(dScaledCayleyInv (-ξ) η) = (2 : ℝ) • η`, so
`ddτ_ξ = Ad_{τ(ξ)} ∘ ddτ⁻¹_{-ξ}` fails even for the Cayley transform on `SO(2)`. -/
theorem erratum2_dScaledCayley_ne_ad_dScaledCayleyInv_neg :
    ∃ ξ η : Matrix (Fin 2) (Fin 2) ℝ,
      ξ ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ ∧
        dScaledCayley ξ η = (1 / 2 : ℝ) • η ∧
        scaledCayley ξ * dScaledCayleyInv (-ξ) η * (scaledCayley ξ)⁻¹ = (2 : ℝ) • η ∧
        dScaledCayley ξ η ≠ scaledCayley ξ * dScaledCayleyInv (-ξ) η * (scaledCayley ξ)⁻¹ := by
  let ξ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 2 else if i.1 = 1 ∧ j.1 = 0 then -2 else 0
  have hso : ξ ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [ξ]
  let invSub : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of fun i j ↦
    if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then 1 else -1
  let invAdd : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of fun i j ↦
    if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then -1 else 1
  let cayVal : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  let cayInvVal : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  have hsub_inv : (1 - (1 / 2 : ℝ) • ξ)⁻¹ = invSub := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ξ, invSub] <;> norm_num)
  have hadd_inv : (1 + (1 / 2 : ℝ) • ξ)⁻¹ = invAdd := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ξ, invAdd] <;> norm_num)
  have hcay : scaledCayley ξ = cayVal := by
    rw [scaledCayley_def, hsub_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ξ, invSub, cayVal] <;> norm_num
  have hcay_inv : (scaledCayley ξ)⁻¹ = cayInvVal := by
    rw [hcay]; exact Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, cayVal, cayInvVal])
  have hd : dScaledCayley ξ ξ = (1 / 2 : ℝ) • ξ := by
    rw [dScaledCayley_def, hsub_inv, hadd_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ξ, invSub, invAdd] <;> norm_num
  have had : scaledCayley ξ * dScaledCayleyInv (-ξ) ξ * (scaledCayley ξ)⁻¹ = (2 : ℝ) • ξ := by
    rw [hcay_inv, hcay, dScaledCayleyInv_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ξ, cayVal, cayInvVal] <;> norm_num
  refine ⟨ξ, ξ, hso, hd, had, fun h ↦ ?_⟩
  rw [hd, had] at h; have h01 := congrFun (congrFun h 0) 1; simp [ξ] at h01; norm_num at h01

/-- **Sharp Positive Repair 2a**: For any `ξ` such that `1 ± (1 / 2 : ℝ) • ξ` are units,
the corrected right-trivialization identity (without inverse on `-ξ`) holds:
`dScaledCayley ξ η = scaledCayley ξ * dScaledCayley (-ξ) η * (scaledCayley ξ)⁻¹`. -/
theorem erratum2_dScaledCayley_eq_ad_dScaledCayley_neg {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {ξ : Matrix n n 𝕜} (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ))
    (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) (η : Matrix n n 𝕜) :
    dScaledCayley ξ η = scaledCayley ξ * dScaledCayley (-ξ) η * (scaledCayley ξ)⁻¹ := by
  have hsub_neg : IsUnit (1 - (1 / 2 : ℝ) • (-ξ)) := by
    simpa [smul_neg, sub_neg_eq_add] using hadd
  have hadd_neg : IsUnit (1 + (1 / 2 : ℝ) • (-ξ)) := by
    simpa [smul_neg, ← sub_eq_add_neg] using hsub
  have hconj := dScaledCayleyInv_conj_scaledCayley hsub hadd (dScaledCayley (-ξ) η)
  rw [dScaledCayleyInv_dScaledCayley hsub_neg hadd_neg] at hconj
  have hres := congrArg (dScaledCayley ξ) hconj
  rw [dScaledCayley_dScaledCayleyInv hsub hadd] at hres
  exact hres.symm

/-- **Sharp Positive Repair 2b**: On `so(n, ℝ)`, `1 ± (1 / 2 : ℝ) • ξ` are unconditionally
invertible, so `dScaledCayley ξ η = Ad_{cay(ξ)}(dScaledCayley (-ξ) η)` holds for all
`ξ ∈ LieAlgebra.Orthogonal.so n ℝ` and `η : Matrix n n ℝ`. -/
theorem erratum2_dScaledCayley_eq_ad_dScaledCayley_neg_of_mem_so {n : Type*} [Fintype n]
    [DecidableEq n] {ξ : Matrix n n ℝ} (hξ : ξ ∈ LieAlgebra.Orthogonal.so n ℝ)
    (η : Matrix n n ℝ) :
    dScaledCayley ξ η = scaledCayley ξ * dScaledCayley (-ξ) η * (scaledCayley ξ)⁻¹ := by
  have hhalf : (1 / 2 : ℝ) • ξ ∈ skewAdjoint (Matrix n n ℝ) := by
    rw [Matrix.mem_skewAdjoint_matrix_iff, transpose_real_smul_ea,
      (LieAlgebra.Orthogonal.mem_so _ _ _).mp hξ, smul_neg]
  exact erratum2_dScaledCayley_eq_ad_dScaledCayley_neg
    (Matrix.isUnit_one_sub_of_mem_skewAdjoint hhalf)
    (Matrix.isUnit_one_add_of_mem_skewAdjoint hhalf) η

end Erratum2

/-! ### Erratum 3: Unconditional Group Preservation & Implicit Step
(`rk_cayley.tex:12`, `numerics.tex:156`) -/

section Erratum3

private lemma sp_diag_mem_quadraticLieSubalgebra :
    Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (-1 : ℝ))) ∈
      quadraticLieSubalgebra (Matrix.J (Fin 1) ℝ) := by
  rw [mem_quadraticLieSubalgebra_J_iff_sp, Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ by simp, fun i j ↦ by simp, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j; simp

private lemma sp_upper_mem_quadraticLieSubalgebra :
    (Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) (1 : ℝ)) ∈
      quadraticLieSubalgebra (Matrix.J (Fin 1) ℝ) := by
  rw [mem_quadraticLieSubalgebra_J_iff_sp, Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- **Disproof of Erratum 3a (`rk_cayley.tex:12`)**: For the non-compact quadratic Lie group
`Sp(2, ℝ)` (`J = Matrix.J (Fin 1) ℝ`), step size `h = 2`, and `A = diag(1, -1) ∈ sp(1, ℝ)`,
the matrix `1 - (h / 2) • A` is singular and the linear Runge--Kutta step equation
`g₁ * (1 - (h / 2) • A) = 1 + (h / 2) • A` has no solution `g₁` in `M₂(ℝ)`. -/
theorem erratum3_sp_two_cayley_not_unit :
    let J := Matrix.J (Fin 1) ℝ
    let h : ℝ := 2
    let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
    A ∈ quadraticLieSubalgebra J ∧
      ¬ IsUnit (1 - (h / 2 : ℝ) • A) ∧
      ¬ ∃ g₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
          g₁ * (1 - (h / 2 : ℝ) • A) = 1 + (h / 2 : ℝ) • A := by
  intro J h A
  refine ⟨sp_diag_mem_quadraticLieSubalgebra, fun hu ↦ ?_, ?_⟩
  · have hdet : IsUnit (1 - (h / 2 : ℝ) • A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hdiag : 1 - (h / 2 : ℝ) • A = Matrix.diagonal (Sum.elim (fun _ ↦ (0 : ℝ))
        (fun _ ↦ (2 : ℝ))) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> simp [h, A]; norm_num
    rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type] at hdet; simp at hdet
  · rintro ⟨g₁, hg₁⟩
    have h00 := congrFun (congrFun hg₁ (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      h, A] at h00
    norm_num at h00

section Erratum3Calculus

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- **Disproof of Erratum 3b (`numerics.tex:156`)**: With `J = Matrix.J (Fin 1) ℝ`, `h = 2`,
`A = diag(1, -1) ∈ sp(1, ℝ)`, constant map `B _ := A` (from linear Hamiltonian
`H(μ) = ⟪Aᴴ, μ⟫_ℝ`), and `μ₀ = [[0, 1], [0, 0]] ∈ sp(1, ℝ)`, the implicit step equation
`dScaledCayleyInv (h • B μc) μc = μ₀` has no solution `μc` anywhere in `M₂(ℝ)`. -/
theorem erratum3_implicit_step_no_solution :
    let J := Matrix.J (Fin 1) ℝ
    let h : ℝ := 2
    let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
    let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ A
    let μ₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.single (Sum.inl 0) (Sum.inr 0) 1
    A ∈ quadraticLieSubalgebra J ∧
      μ₀ ∈ quadraticLieSubalgebra J ∧
      (∀ μ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        HasFDerivAt (fun x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ inner ℝ Aᴴ x)
          (frobeniusRealDualCLM Aᴴ) μ) ∧
      ∀ μc : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        dScaledCayleyInv (h • B μc) μc ≠ μ₀ := by
  intro J h A B μ₀
  refine ⟨sp_diag_mem_quadraticLieSubalgebra, sp_upper_mem_quadraticLieSubalgebra,
    fun μ ↦ ?_, fun μc heq ↦ ?_⟩
  · rw [show (fun x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ inner ℝ Aᴴ x) =
      ⇑(frobeniusRealDualCLM Aᴴ) from funext fun x ↦ (frobeniusRealDualCLM_apply Aᴴ x).symm]
    exact (frobeniusRealDualCLM Aᴴ).hasFDerivAt
  · rw [dScaledCayleyInv_def] at heq
    have h01 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, Matrix.single_apply, h, B, A,
      μ₀] at h01
    norm_num at h01

end Erratum3Calculus

private lemma existsUnique_dScaledCayleyInv_mem {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {J ξ : Matrix n n 𝕜} (hξ : ξ ∈ quadraticLieSubalgebra J)
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    ∀ μ₀ ∈ quadraticLieSubalgebra J,
      ∃! μc : Matrix n n 𝕜, μc ∈ quadraticLieSubalgebra J ∧
        dScaledCayleyInv ξ μc = μ₀ := fun μ₀ hμ₀ ↦ by
  refine ⟨dScaledCayley ξ μ₀,
    ⟨dScaledCayley_mem_quadraticLieSubalgebra hξ hμ₀ hsub hadd,
      dScaledCayleyInv_dScaledCayley hsub hadd μ₀⟩,
    fun μc ⟨_, hμc⟩ ↦ by rw [← hμc, dScaledCayley_dScaledCayleyInv hsub hadd]⟩

/-- **Sharp Positive Repair 3a (`SO(n)` unconditional case)**: For `J = 1` over `ℝ` (`so(n, ℝ)`
and `O(n)`), every `ξ ∈ quadraticLieSubalgebra 1`, every `h : ℝ`, and every
`g₀ ∈ quadraticSubgroup 1` yield units `1 ± (h / 2 : ℝ) • ξ`, a unique group-preserving linear step
`g₁ = g₀ * scaledCayley (h • ξ) ∈ quadraticSubgroup 1`, and an invertible implicit step operator
`dScaledCayleyInv (h • ξ)` on `so(n, ℝ)`. -/
theorem erratum3_so_unconditional_step_and_cayley {n : Type*} [Fintype n] [DecidableEq n]
    (g₀ : GL n ℝ) (hg₀ : g₀ ∈ quadraticSubgroup (1 : Matrix n n ℝ))
    {ξ : Matrix n n ℝ} (hξ : ξ ∈ quadraticLieSubalgebra (1 : Matrix n n ℝ)) (h : ℝ) :
    IsUnit (1 - (h / 2 : ℝ) • ξ) ∧ IsUnit (1 + (h / 2 : ℝ) • ξ) ∧
      (∃! g₁ : Matrix n n ℝ,
        g₁ * (1 - (h / 2 : ℝ) • ξ) = (g₀ : Matrix n n ℝ) * (1 + (h / 2 : ℝ) • ξ) ∧
        ∃ u₁ : IsUnit g₁, u₁.unit ∈ quadraticSubgroup (1 : Matrix n n ℝ)) ∧
      ∀ μ₀ ∈ quadraticLieSubalgebra (1 : Matrix n n ℝ),
        ∃! μc : Matrix n n ℝ,
          μc ∈ quadraticLieSubalgebra (1 : Matrix n n ℝ) ∧
          dScaledCayleyInv (h • ξ) μc = μ₀ := by
  have hso : (h / 2 : ℝ) • ξ ∈ skewAdjoint (Matrix n n ℝ) := by
    rw [Matrix.mem_skewAdjoint_matrix_iff, transpose_real_smul_ea,
      (LieAlgebra.Orthogonal.mem_so _ _ _).mp (mem_quadraticLieSubalgebra_one_iff_so.mp hξ),
      smul_neg]
  have hsub' := Matrix.isUnit_one_sub_of_mem_skewAdjoint hso
  have hadd' := Matrix.isUnit_one_add_of_mem_skewAdjoint hso
  have heq_smul : (1 / 2 : ℝ) • (h • ξ) = (h / 2 : ℝ) • ξ := by rw [smul_smul]; congr 1; ring
  have hsub : IsUnit (1 - (1 / 2 : ℝ) • (h • ξ)) := heq_smul ▸ hsub'
  have hadd : IsUnit (1 + (1 / 2 : ℝ) • (h • ξ)) := heq_smul ▸ hadd'
  have hcay_mem := scaledCayley_mem_quadraticSubgroup
    ((quadraticLieSubalgebra _).smul_mem h hξ) hsub hadd
  have hdsub : IsUnit (1 - (h / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub'
  refine ⟨hsub', hadd', ⟨(g₀ : Matrix n n ℝ) * scaledCayley (h • ξ), ⟨?_, ?_⟩, ?_⟩,
      existsUnique_dScaledCayleyInv_mem ((quadraticLieSubalgebra _).smul_mem h hξ) hsub hadd⟩
  · rw [scaledCayley_eq_mul_inv, heq_smul, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ hdsub, Matrix.mul_one]
  · refine ⟨g₀.isUnit.mul (isUnit_scaledCayley hsub hadd), ?_⟩
    simpa using (quadraticSubgroup (1 : Matrix n n ℝ)).mul_mem hg₀ hcay_mem
  · rintro g₁ ⟨hg₁, -⟩
    have h1 := congrArg (fun M ↦ M * (1 - (h / 2 : ℝ) • ξ)⁻¹) hg₁
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hdsub, Matrix.mul_one] at h1
    rw [h1, scaledCayley_eq_mul_inv, heq_smul, Matrix.mul_assoc]

/-- **Sharp Positive Repair 3b (General quadratic `G_J` under quantitative step bound)**:
For any invertible `J : Matrix n n 𝕜`, any `ξ ∈ quadraticLieSubalgebra J`, and any step size `h`
satisfying `|h| * ‖ξ‖ < 2` in the Frobenius norm, both `1 ± (h / 2) • ξ` are invertible,
`scaledCayley (h • ξ)` lies in `quadraticSubgroup J`, and `dScaledCayleyInv (h • ξ)` is
invertible on `quadraticLieSubalgebra J` with inverse `dScaledCayley (h • ξ)`. -/
theorem erratum3_quadratic_step_of_norm_lt_two {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {J : Matrix n n 𝕜} (hJ : IsUnit J)
    {ξ : Matrix n n 𝕜} (hξ : ξ ∈ quadraticLieSubalgebra J) {h : ℝ}
    (hh : |h| * ‖ξ‖ < 2) :
    ∃ (hsub : IsUnit (1 - (1 / 2 : ℝ) • (h • ξ))) (hadd : IsUnit (1 + (1 / 2 : ℝ) • (h • ξ))),
      (isUnit_scaledCayley hsub hadd).unit ∈ quadraticSubgroup J ∧
      ∀ μ₀ ∈ quadraticLieSubalgebra J,
        ∃! μc : Matrix n n 𝕜,
          μc ∈ quadraticLieSubalgebra J ∧
          dScaledCayleyInv (h • ξ) μc = μ₀ := by
  have hnorm : ‖(1 / 2 : ℝ) • (h • ξ)‖ < 1 := by
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]; linarith
  have hsub := isUnit_one_sub_of_norm_lt_one hnorm
  have hadd := (isUnit_one_add_half_iff_isUnit_one_sub_half_of_mem_quadraticLieSubalgebra hJ
    ((quadraticLieSubalgebra J).smul_mem h hξ)).mpr hsub
  exact ⟨hsub, hadd, scaledCayley_mem_quadraticSubgroup
    ((quadraticLieSubalgebra J).smul_mem h hξ) hsub hadd,
    existsUnique_dScaledCayleyInv_mem ((quadraticLieSubalgebra J).smul_mem h hξ) hsub hadd⟩

end Erratum3

end Papers.arxiv_2112_13721

end
