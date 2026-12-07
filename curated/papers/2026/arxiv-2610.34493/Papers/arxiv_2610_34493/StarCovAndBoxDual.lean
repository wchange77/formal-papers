module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Affine Star Covariance Family and Global Lagrangian Box Dual Lower Bounds

Formalization of Appendices B.1 and E of Ahadi and Paynabar,
*Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Affine star covariance family**:
   block star-shaped covariance matrix `starCovMatrix d u` with unit `(0, 0)` entry, diagonal block
   `D = diag(d₁, ..., d_r) ≻ 0`, and off-diagonal vector `D^{1/2} u`, together with symmetry
   `isSymm_starCovMatrix` and Schur-complement positive-semidefiniteness characterization
   `posSemidef_starCovMatrix_iff` (`Σ(u) ≽ 0 ↔ ‖u‖² ≤ 1`).
2. **Global Lagrangian and coordinate-box dual lower bounds** (Appendix E):
   trace nonnegativity `trace_mul_nonneg_of_posSemidef`, the Hilbert-space Lagrangian/PSD dual
   bound `lagrangian_dual_lower_bound`, closed-form box linear minimization `jointBox`,
   `jointBoxMin`, vertex attainment `exists_mem_jointBox_jointPairing_eq`, and the global `sInf`
   dual lower bounds `joint_box_dual_sInf_lower_bound` and
   `joint_box_dual_sInf_lower_bound_of_subset`.

## Main declarations

- `Papers.arxiv_2610_34493.starCovMatrix`,
  `Papers.arxiv_2610_34493.isSymm_starCovMatrix`,
  `Papers.arxiv_2610_34493.posSemidef_starCovMatrix_iff`.
- `Papers.arxiv_2610_34493.trace_mul_nonneg_of_posSemidef`,
  `Papers.arxiv_2610_34493.lagrangian_dual_lower_bound`,
  `Papers.arxiv_2610_34493.jointPairing`, `Papers.arxiv_2610_34493.jointBox`,
  `Papers.arxiv_2610_34493.jointBoxMin`,
  `Papers.arxiv_2610_34493.exists_mem_jointBox_jointPairing_eq`,
  `Papers.arxiv_2610_34493.sInf_jointPairing_jointBox_eq`,
  `Papers.arxiv_2610_34493.joint_box_dual_lower_bound`,
  `Papers.arxiv_2610_34493.joint_box_dual_sInf_lower_bound`,
  `Papers.arxiv_2610_34493.joint_box_dual_sInf_lower_bound_of_subset`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Appendix B.1 (`\label{app:computational}`, lines 907–915): Section 1.
- Appendix E (lines 1026–1053): Section 2.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_34493

/-! ### 1. Affine Star Covariance Family -/

/-- Block star covariance matrix `\Sigma(u)` of size `(1 + r) × (1 + r)` with `(0, 0)` entry
`1`, off-diagonal block `D^{1/2} u`, and diagonal block `D = diag(d₁, ..., d_r)`. -/
noncomputable def starCovMatrix {r : ℕ} (d : Fin r → ℝ)
    (u : EuclideanSpace ℝ (Fin r)) : Matrix (Fin (1 + r)) (Fin (1 + r)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 1 (fun j' ↦ Real.sqrt (d j') * u j') (j.cast (Nat.add_comm 1 r)))
      (fun i' ↦ Fin.cases (Real.sqrt (d i') * u i')
        (fun j' ↦ if i' = j' then d i' else 0) (j.cast (Nat.add_comm 1 r)))
      (i.cast (Nat.add_comm 1 r))

theorem starCovMatrix_def {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    starCovMatrix d u = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases 1 (fun j' ↦ Real.sqrt (d j') * u j') (j.cast (Nat.add_comm 1 r)))
        (fun i' ↦ Fin.cases (Real.sqrt (d i') * u i')
          (fun j' ↦ if i' = j' then d i' else 0) (j.cast (Nat.add_comm 1 r)))
        (i.cast (Nat.add_comm 1 r)) := by
  rfl

@[simp, grind =]
theorem starCovMatrix_apply {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r))
    (i j : Fin (1 + r)) :
    starCovMatrix d u i j =
      Fin.cases
        (Fin.cases 1 (fun j' ↦ Real.sqrt (d j') * u j') (j.cast (Nat.add_comm 1 r)))
        (fun i' ↦ Fin.cases (Real.sqrt (d i') * u i')
          (fun j' ↦ if i' = j' then d i' else 0) (j.cast (Nat.add_comm 1 r)))
        (i.cast (Nat.add_comm 1 r)) := by
  rfl

/-- Top-left `(0, 0)` entry of `starCovMatrix d u`. -/
theorem starCovMatrix_zero_zero {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    starCovMatrix d u 0 0 = 1 := by
  simp

/-- Top-right `(0, j + 1)` entry of `starCovMatrix d u`. -/
theorem starCovMatrix_zero_succ {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r))
    (j : Fin r) :
    starCovMatrix d u 0 ((j.succ).cast (Nat.add_comm r 1)) = Real.sqrt (d j) * u j := by
  simp

/-- Bottom-left `(i + 1, 0)` entry of `starCovMatrix d u`. -/
theorem starCovMatrix_succ_zero {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r))
    (i : Fin r) :
    starCovMatrix d u ((i.succ).cast (Nat.add_comm r 1)) 0 = Real.sqrt (d i) * u i := by
  simp

/-- Bottom-right `(i + 1, j + 1)` diagonal-block entry of `starCovMatrix d u`. -/
theorem starCovMatrix_succ_succ {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r))
    (i j : Fin r) :
    starCovMatrix d u ((i.succ).cast (Nat.add_comm r 1))
      ((j.succ).cast (Nat.add_comm r 1)) = if i = j then d i else 0 := by
  simp

/-- Symmetry `(starCovMatrix d u).IsSymm` of the affine star covariance matrix. -/
theorem isSymm_starCovMatrix {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    (starCovMatrix d u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, starCovMatrix_apply]
  induction hi : i.cast (Nat.add_comm 1 r) using Fin.cases <;>
    induction hj : j.cast (Nat.add_comm 1 r) using Fin.cases <;>
    simp only [Fin.cases_zero, Fin.cases_succ]
  rename_i a b
  by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma sum_fin_one_add {r : ℕ} (f : Fin (1 + r) → ℝ) :
    ∑ i : Fin (1 + r), f i =
      f 0 + ∑ i : Fin r, f ((i.succ).cast (Nat.add_comm r 1)) := by
  rw [Fintype.sum_equiv (finCongr (Nat.add_comm 1 r)) f
    (fun i ↦ f (i.cast (Nat.add_comm r 1))) (fun _ ↦ rfl), Fin.sum_univ_succ]
  rfl

private lemma starCovMatrix_quadForm {r : ℕ} (d : Fin r → ℝ)
    (u : EuclideanSpace ℝ (Fin r)) (w : Fin (1 + r) → ℝ) :
    let w₀ := w 0
    let v : Fin r → ℝ := fun i ↦ w ((i.succ).cast (Nat.add_comm r 1))
    star w ⬝ᵥ (starCovMatrix d u *ᵥ w) =
      w₀ ^ 2 + 2 * w₀ * (∑ i : Fin r, u i * (Real.sqrt (d i) * v i)) +
        ∑ i : Fin r, d i * (v i) ^ 2 := by
  intro w₀ v
  simp only [dotProduct, mulVec, star_trivial]
  rw [sum_fin_one_add]
  simp_rw [sum_fin_one_add (fun j ↦ starCovMatrix d u _ j * w j),
    starCovMatrix_zero_zero, starCovMatrix_zero_succ, starCovMatrix_succ_zero,
    starCovMatrix_succ_succ]
  have hdiag : ∀ i : Fin r,
      (∑ j : Fin r, (if i = j then d i else 0) * w ((j.succ).cast (Nat.add_comm r 1))) =
        d i * w ((i.succ).cast (Nat.add_comm r 1)) := by
    intro i
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hdiag]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hcross1 : (∑ i : Fin r, w₀ * (Real.sqrt (d i) * u i * v i)) =
      w₀ * ∑ i : Fin r, u i * (Real.sqrt (d i) * v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcross2 : (∑ i : Fin r, v i * (Real.sqrt (d i) * u i * w₀)) =
      w₀ * ∑ i : Fin r, u i * (Real.sqrt (d i) * v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad : (∑ i : Fin r, v i * (d i * v i)) = ∑ i : Fin r, d i * v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcross3 : (2 * w₀ * ∑ i : Fin r, u i * (Real.sqrt (d i) * v i)) =
      ∑ i : Fin r, 2 * w₀ * (u i * (Real.sqrt (d i) * v i)) :=
    Finset.mul_sum _ _ _
  dsimp only [w₀, v] at *
  rw [hcross1, hcross2, ← hcross3, hquad]
  ring

/-- **Schur-complement positive semidefiniteness characterization of `starCovMatrix`**: for
positive diagonal entries `∀ i, 0 < d i`,
`(starCovMatrix d u).PosSemidef ↔ ‖u‖ ^ 2 ≤ 1`. -/
theorem posSemidef_starCovMatrix_iff {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 < d i)
    (u : EuclideanSpace ℝ (Fin r)) :
    (starCovMatrix d u).PosSemidef ↔ ‖u‖ ^ 2 ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (starCovMatrix d u).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_starCovMatrix d u)
  refine ⟨fun ⟨_, hpsd⟩ ↦ ?_, fun hu ↦ ⟨hHerm, fun w ↦ ?_⟩⟩
  · let w : Fin (1 + r) → ℝ := fun i ↦
      Fin.cases (-‖u‖ ^ 2) (fun j ↦ u j / Real.sqrt (d j)) (i.cast (Nat.add_comm 1 r))
    have hw_nonneg := hpsd w
    rw [starCovMatrix_quadForm] at hw_nonneg
    have hw0 : w 0 = -‖u‖ ^ 2 := by simp [w]
    have hwv : ∀ i : Fin r, w ((i.succ).cast (Nat.add_comm r 1)) = u i / Real.sqrt (d i) := by
      intro i
      simp [w]
    simp_rw [hw0, hwv] at hw_nonneg
    have hsum1 : (∑ i : Fin r, u i * (Real.sqrt (d i) * (u i / Real.sqrt (d i)))) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd i)).ne', Real.norm_eq_abs, sq_abs, sq]
    have hsum2 : (∑ i : Fin r, d i * (u i / Real.sqrt (d i)) ^ 2) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hd i).le, mul_div_cancel₀ _ (hd i).ne', Real.norm_eq_abs, sq_abs]
    rw [hsum1, hsum2] at hw_nonneg
    have hfac : 0 ≤ ‖u‖ ^ 2 * (1 - ‖u‖ ^ 2) := by linarith
    by_cases h0 : ‖u‖ ^ 2 = 0
    · linarith
    · have hpos : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have hsub : 0 ≤ 1 - ‖u‖ ^ 2 := nonneg_of_mul_nonneg_right hfac hpos
      linarith
  · rw [starCovMatrix_quadForm]
    let w₀ := w 0
    let y : Fin r → ℝ := fun i ↦ Real.sqrt (d i) * w ((i.succ).cast (Nat.add_comm r 1))
    have hy_sq : (∑ i : Fin r, d i * w ((i.succ).cast (Nat.add_comm r 1)) ^ 2) =
        ∑ i : Fin r, y i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [y, mul_pow, Real.sq_sqrt (hd i).le]
    change w₀ ^ 2 + 2 * w₀ * (∑ i : Fin r, u i * y i) +
      ∑ i : Fin r, d i * w ((i.succ).cast (Nat.add_comm r 1)) ^ 2 ≥ 0
    rw [hy_sq]
    have hcs : (∑ i : Fin r, u i * y i) ^ 2 ≤ (∑ i : Fin r, u i ^ 2) * (∑ i : Fin r, y i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u y
    have hu_sum : (∑ i : Fin r, u i ^ 2) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hu_sum] at hcs
    have hle_y : (∑ i : Fin r, u i * y i) ^ 2 ≤ ∑ i : Fin r, y i ^ 2 := by
      calc (∑ i : Fin r, u i * y i) ^ 2
          ≤ ‖u‖ ^ 2 * ∑ i : Fin r, y i ^ 2 := hcs
        _ ≤ 1 * ∑ i : Fin r, y i ^ 2 :=
            mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ i : Fin r, y i ^ 2 := one_mul _
    have hcomp : 0 ≤ (w₀ + ∑ i : Fin r, u i * y i) ^ 2 := sq_nonneg _
    linarith

/-! ### 2. Global Lagrangian and Coordinate-Box Dual Lower Bounds -/

/-- For two positive semidefinite real matrices `Y` and `S`, the trace of their product is
nonnegative (`0 ≤ Matrix.trace (Y * S)`). -/
theorem trace_mul_nonneg_of_posSemidef {M : ℕ} {Y S : Matrix (Fin M) (Fin M) ℝ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ Matrix.trace (Y * S) := by
  let U : Matrix (Fin M) (Fin M) ℝ := hY.isHermitian.eigenvectorUnitary
  have hspec : Y = U * Matrix.diagonal hY.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hY.isHermitian.spectral_theorem
  have hcyc : Matrix.trace (Y * S) =
      Matrix.trace (Matrix.diagonal hY.isHermitian.eigenvalues * (Uᴴ * S * U)) := by
    calc Matrix.trace (Y * S)
        = Matrix.trace ((U * Matrix.diagonal hY.isHermitian.eigenvalues * Uᴴ) * S) := by
          conv_lhs => rw [hspec]
      _ = Matrix.trace ((U * Matrix.diagonal hY.isHermitian.eigenvalues) * (Uᴴ * S)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Uᴴ * S) * (U * Matrix.diagonal hY.isHermitian.eigenvalues)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * S * U) * Matrix.diagonal hY.isHermitian.eigenvalues) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal hY.isHermitian.eigenvalues * (Uᴴ * S * U)) :=
          Matrix.trace_mul_comm _ _
  rw [hcyc]
  have hB : (Uᴴ * S * U).PosSemidef := hS.conjTranspose_mul_mul_same U
  have hdiag_mul : Matrix.trace (Matrix.diagonal hY.isHermitian.eigenvalues * (Uᴴ * S * U)) =
      ∑ i : Fin M, hY.isHermitian.eigenvalues i * (Uᴴ * S * U) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdiag_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hY.eigenvalues_nonneg i) hB.diag_nonneg

private lemma inner_sub_le_mul_of_norm_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w b u : F} {r lam : ℝ}
    (hw : ‖w - b‖ ≤ r) (hlam : 0 ≤ lam) (hu : ‖u‖ ≤ 1) :
    lam * ⟪u, w⟫_ℝ ≤ lam * ⟪u, b⟫_ℝ + lam * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have hcs : ⟪u, w - b⟫_ℝ ≤ r := by
    calc ⟪u, w - b⟫_ℝ
        ≤ ‖u‖ * ‖w - b‖ := real_inner_le_norm u (w - b)
      _ ≤ 1 * r := mul_le_mul hu hw (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  rw [inner_sub_right] at hcs
  have hmul : lam * (⟪u, w⟫_ℝ - ⟪u, b⟫_ℝ) ≤ lam * r := mul_le_mul_of_nonneg_left hcs hlam
  linarith

/-- **Abstract inner-product and PSD Lagrangian dual lower bound** (Appendix E):
for any `θ` satisfying the subgradient inequality `f θ₀ + ⟪g, θ - θ₀⟫_ℝ ≤ f θ`, ellipsoid
bound `‖A θ - b‖ ≤ r`, and `(Sigma θ).PosSemidef`, and any dual multipliers `lam ≥ 0`, `‖u‖ ≤ 1`,
and `Y.PosSemidef`, the dualized linear-plus-trace expression lower-bounds `f θ`. -/
theorem lagrangian_dual_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {M : ℕ}
    {f : E → ℝ} {θ₀ θ g : E} {A : E →L[ℝ] F} {b : F} {r : ℝ}
    {Sigma : E → Matrix (Fin M) (Fin M) ℝ}
    (hf : f θ₀ + ⟪g, θ - θ₀⟫_ℝ ≤ f θ)
    (hA : ‖A θ - b‖ ≤ r)
    (hS : (Sigma θ).PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : F} (hu : ‖u‖ ≤ 1)
    {Y : Matrix (Fin M) (Fin M) ℝ} (hY : Y.PosSemidef) :
    f θ₀ - ⟪g, θ₀⟫_ℝ - lam * ⟪u, b⟫_ℝ - lam * r +
      (⟪g + lam • A.adjoint u, θ⟫_ℝ - Matrix.trace (Y * Sigma θ)) ≤ f θ := by
  have hg : ⟪g, θ - θ₀⟫_ℝ = ⟪g, θ⟫_ℝ - ⟪g, θ₀⟫_ℝ := inner_sub_right g θ θ₀
  have hadj : ⟪g + lam • A.adjoint u, θ⟫_ℝ = ⟪g, θ⟫_ℝ + lam * ⟪u, A θ⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hcone := inner_sub_le_mul_of_norm_le hA hlam hu
  have htr : 0 ≤ Matrix.trace (Y * Sigma θ) := trace_mul_nonneg_of_posSemidef hY hS
  linarith

/-- Canonical bilinear pairing on `EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ`. -/
noncomputable def jointPairing {M : ℕ}
    (d θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ⟪d.1, θ.1⟫_ℝ + ∑ i : Fin M, ∑ j : Fin M, d.2 i j * θ.2 i j

theorem jointPairing_def {M : ℕ}
    (d θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointPairing d θ = ⟪d.1, θ.1⟫_ℝ + ∑ i : Fin M, ∑ j : Fin M, d.2 i j * θ.2 i j := by
  rfl

@[simp, grind =]
theorem jointPairing_apply {M : ℕ}
    (d θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointPairing d θ = ⟪d.1, θ.1⟫_ℝ + ∑ i : Fin M, ∑ j : Fin M, d.2 i j * θ.2 i j := by
  rfl

/-- Coordinate box `[μLo, μHi] × [SLo, SHi]` in
`EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ`. -/
def jointBox {M : ℕ} (μLo μHi : Fin M → ℝ)
    (SLo SHi : Fin M → Fin M → ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ | (∀ i, μLo i ≤ θ.1 i ∧ θ.1 i ≤ μHi i) ∧
    (∀ i j, SLo i j ≤ θ.2 i j ∧ θ.2 i j ≤ SHi i j)}

theorem jointBox_def {M : ℕ} (μLo μHi : Fin M → ℝ) (SLo SHi : Fin M → Fin M → ℝ) :
    jointBox μLo μHi SLo SHi =
      {θ | (∀ i, μLo i ≤ θ.1 i ∧ θ.1 i ≤ μHi i) ∧
        (∀ i j, SLo i j ≤ θ.2 i j ∧ θ.2 i j ≤ SHi i j)} := by
  rfl

@[simp, grind =]
theorem mem_jointBox_iff {M : ℕ} (μLo μHi : Fin M → ℝ)
    (SLo SHi : Fin M → Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ jointBox μLo μHi SLo SHi ↔
      (∀ i, μLo i ≤ θ.1 i ∧ θ.1 i ≤ μHi i) ∧
      (∀ i j, SLo i j ≤ θ.2 i j ∧ θ.2 i j ≤ SHi i j) := by
  rfl

/-- Explicit closed-form minimum of `θ ↦ jointPairing d θ` over `jointBox μLo μHi SLo SHi`,
selecting the lower bound when the coefficient is nonnegative and the upper bound otherwise. -/
noncomputable def jointBoxMin {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (μLo μHi : Fin M → ℝ) (SLo SHi : Fin M → Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, if 0 ≤ d.1 i then d.1 i * μLo i else d.1 i * μHi i) +
    ∑ i : Fin M, ∑ j : Fin M, if 0 ≤ d.2 i j then d.2 i j * SLo i j else d.2 i j * SHi i j

theorem jointBoxMin_def {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (μLo μHi : Fin M → ℝ) (SLo SHi : Fin M → Fin M → ℝ) :
    jointBoxMin d μLo μHi SLo SHi =
      (∑ i : Fin M, if 0 ≤ d.1 i then d.1 i * μLo i else d.1 i * μHi i) +
        ∑ i : Fin M, ∑ j : Fin M,
          if 0 ≤ d.2 i j then d.2 i j * SLo i j else d.2 i j * SHi i j := by
  rfl

@[simp, grind =]
theorem jointBoxMin_apply {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (μLo μHi : Fin M → ℝ) (SLo SHi : Fin M → Fin M → ℝ) :
    jointBoxMin d μLo μHi SLo SHi =
      (∑ i : Fin M, if 0 ≤ d.1 i then d.1 i * μLo i else d.1 i * μHi i) +
        ∑ i : Fin M, ∑ j : Fin M,
          if 0 ≤ d.2 i j then d.2 i j * SLo i j else d.2 i j * SHi i j := by
  rfl

private lemma ite_mul_le_of_mem_Icc {c x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (if 0 ≤ c then c * lo else c * hi) ≤ c * x := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hlo hc
  · simp only [hc, ↓reduceIte]
    exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hc)

/-- Coordinate-box lower bound: for every `θ ∈ jointBox μLo μHi SLo SHi`,
`jointBoxMin d μLo μHi SLo SHi ≤ jointPairing d θ`. -/
theorem jointBoxMin_le {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    {θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ : θ ∈ jointBox μLo μHi SLo SHi) :
    jointBoxMin d μLo μHi SLo SHi ≤ jointPairing d θ := by
  rw [mem_jointBox_iff] at hθ
  simp only [jointBoxMin_apply, jointPairing_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  · rw [mul_comm (θ.1 i) (d.1 i)]
    exact ite_mul_le_of_mem_Icc (hθ.1 i).1 (hθ.1 i).2
  · exact ite_mul_le_of_mem_Icc (hθ.2 i j).1 (hθ.2 i j).2

/-- Attainment of `jointBoxMin` at the extreme box vertex whenever `μLo ≤ μHi` and
`SLo ≤ SHi`. -/
theorem exists_mem_jointBox_jointPairing_eq {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (hμ : ∀ i, μLo i ≤ μHi i) (hS : ∀ i j, SLo i j ≤ SHi i j) :
    ∃ θ ∈ jointBox μLo μHi SLo SHi, jointPairing d θ = jointBoxMin d μLo μHi SLo SHi := by
  refine ⟨(WithLp.toLp 2 fun i ↦ if 0 ≤ d.1 i then μLo i else μHi i,
    Matrix.of fun i j ↦ if 0 ≤ d.2 i j then SLo i j else SHi i j), ?_, ?_⟩
  · rw [mem_jointBox_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hc : 0 ≤ d.1 i <;> simp [hc, hμ i]
    · by_cases hc : 0 ≤ d.2 i j <;> simp [hc, hS i j]
  · simp only [jointPairing_apply, jointBoxMin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : 0 ≤ d.1 i <;> simp [hc, mul_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hc : 0 ≤ d.2 i j <;> simp [hc]

/-- Exact `sInf` equality `sInf (jointPairing d '' jointBox μLo μHi SLo SHi) = jointBoxMin ...`
for nonempty coordinate boxes. -/
theorem sInf_jointPairing_jointBox_eq {M : ℕ}
    (d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (hμ : ∀ i, μLo i ≤ μHi i) (hS : ∀ i j, SLo i j ≤ SHi i j) :
    sInf (jointPairing d '' jointBox μLo μHi SLo SHi) = jointBoxMin d μLo μHi SLo SHi := by
  obtain ⟨θs, hθs, hatt⟩ := exists_mem_jointBox_jointPairing_eq d hμ hS
  refine IsLeast.csInf_eq ⟨⟨θs, hθs, hatt⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact jointBoxMin_le d hθ

/-- Pointwise Lagrangian and coordinate-box dual lower bound on
`EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ` (Appendix E). -/
theorem joint_box_dual_lower_bound {M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ}
    {θ₀ θ g : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {A₁ : EuclideanSpace ℝ (Fin M) →L[ℝ] F}
    {A₂ : Matrix (Fin M) (Fin M) ℝ → F}
    {A₂_adj : F → Matrix (Fin M) (Fin M) ℝ}
    (hA₂ : ∀ (u : F) (S : Matrix (Fin M) (Fin M) ℝ),
      ⟪u, A₂ S⟫_ℝ = ∑ i : Fin M, ∑ j : Fin M, A₂_adj u i j * S i j)
    {b : F} {r : ℝ}
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (hθ_box : θ ∈ jointBox μLo μHi SLo SHi)
    (hf : f θ₀ + jointPairing g (θ - θ₀) ≤ f θ)
    (hA : ‖A₁ θ.1 + A₂ θ.2 - b‖ ≤ r)
    (hS : θ.2.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : F} (hu : ‖u‖ ≤ 1)
    {Y : Matrix (Fin M) (Fin M) ℝ} (hY : Y.PosSemidef) :
    let d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ :=
      (g.1 + lam • A₁.adjoint u, g.2 + lam • A₂_adj u - Y)
    f θ₀ - jointPairing g θ₀ - lam * ⟪u, b⟫_ℝ - lam * r + jointBoxMin d μLo μHi SLo SHi ≤ f θ := by
  intro d
  have hbox : jointBoxMin d μLo μHi SLo SHi ≤ jointPairing d θ := jointBoxMin_le d hθ_box
  have hYsym : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
  have htr_eq : Matrix.trace (Y * θ.2) = ∑ i : Fin M, ∑ j : Fin M, Y i j * θ.2 i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hYsym.apply i j]
  have hd_eq : jointPairing d θ =
      jointPairing g θ + lam * ⟪u, A₁ θ.1 + A₂ θ.2⟫_ℝ - Matrix.trace (Y * θ.2) := by
    simp only [jointPairing_apply, d, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      inner_add_right, hA₂ u θ.2, htr_eq]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp only [RCLike.conj_to_real]
    ring
  have hg_sub : jointPairing g (θ - θ₀) = jointPairing g θ - jointPairing g θ₀ := by
    simp only [jointPairing_apply, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply]
    rw [inner_sub_right]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hcone := inner_sub_le_mul_of_norm_le hA hlam hu
  have htr : 0 ≤ Matrix.trace (Y * θ.2) := trace_mul_nonneg_of_posSemidef hY hS
  linarith

/-- **Global `sInf` dual lower bound over `C_joint ∩ Box`** (Appendix E, lines 1034–1045):
any choice of dual variables `lam ≥ 0`, `‖u‖ ≤ 1`, and `Y succeq 0` yields a valid global
lower bound on `sInf (f '' (C_joint ∩ jointBox μLo μHi SLo SHi))`. -/
theorem joint_box_dual_sInf_lower_bound {M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ}
    {θ₀ g : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {A₁ : EuclideanSpace ℝ (Fin M) →L[ℝ] F}
    {A₂ : Matrix (Fin M) (Fin M) ℝ → F}
    {A₂_adj : F → Matrix (Fin M) (Fin M) ℝ}
    (hA₂ : ∀ (u : F) (S : Matrix (Fin M) (Fin M) ℝ),
      ⟪u, A₂ S⟫_ℝ = ∑ i : Fin M, ∑ j : Fin M, A₂_adj u i j * S i j)
    {b : F} {r : ℝ}
    {C_joint : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (h_ne : (C_joint ∩ jointBox μLo μHi SLo SHi).Nonempty)
    (hC_sub : ∀ θ ∈ C_joint, ‖A₁ θ.1 + A₂ θ.2 - b‖ ≤ r ∧ θ.2.PosSemidef)
    (hf : ∀ θ ∈ C_joint ∩ jointBox μLo μHi SLo SHi,
      f θ₀ + jointPairing g (θ - θ₀) ≤ f θ)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : F} (hu : ‖u‖ ≤ 1)
    {Y : Matrix (Fin M) (Fin M) ℝ} (hY : Y.PosSemidef) :
    let d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ :=
      (g.1 + lam • A₁.adjoint u, g.2 + lam • A₂_adj u - Y)
    f θ₀ - jointPairing g θ₀ - lam * ⟪u, b⟫_ℝ - lam * r + jointBoxMin d μLo μHi SLo SHi ≤
      sInf (f '' (C_joint ∩ jointBox μLo μHi SLo SHi)) := by
  intro d
  refine le_csInf (h_ne.image f) ?_
  rintro _ ⟨θ, ⟨hθC, hθBox⟩, rfl⟩
  exact joint_box_dual_lower_bound hA₂ hθBox (hf θ ⟨hθC, hθBox⟩)
    (hC_sub θ hθC).1 (hC_sub θ hθC).2 hlam hu hY

/-- **Global `sInf` dual lower bound over `C_joint` enclosed in `Box`**
(Appendix E, lines 1034–1045): when `C_joint ⊆ jointBox μLo μHi SLo SHi` and `C_joint` is
nonempty, the dualized box minimum lower-bounds `sInf (f '' C_joint)`. -/
theorem joint_box_dual_sInf_lower_bound_of_subset {M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ}
    {θ₀ g : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {A₁ : EuclideanSpace ℝ (Fin M) →L[ℝ] F}
    {A₂ : Matrix (Fin M) (Fin M) ℝ → F}
    {A₂_adj : F → Matrix (Fin M) (Fin M) ℝ}
    (hA₂ : ∀ (u : F) (S : Matrix (Fin M) (Fin M) ℝ),
      ⟪u, A₂ S⟫_ℝ = ∑ i : Fin M, ∑ j : Fin M, A₂_adj u i j * S i j)
    {b : F} {r : ℝ}
    {C_joint : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (h_ne : C_joint.Nonempty)
    (h_box : C_joint ⊆ jointBox μLo μHi SLo SHi)
    (hC_sub : ∀ θ ∈ C_joint, ‖A₁ θ.1 + A₂ θ.2 - b‖ ≤ r ∧ θ.2.PosSemidef)
    (hf : ∀ θ ∈ C_joint, f θ₀ + jointPairing g (θ - θ₀) ≤ f θ)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : F} (hu : ‖u‖ ≤ 1)
    {Y : Matrix (Fin M) (Fin M) ℝ} (hY : Y.PosSemidef) :
    let d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ :=
      (g.1 + lam • A₁.adjoint u, g.2 + lam • A₂_adj u - Y)
    f θ₀ - jointPairing g θ₀ - lam * ⟪u, b⟫_ℝ - lam * r + jointBoxMin d μLo μHi SLo SHi ≤
      sInf (f '' C_joint) := by
  have hinter : C_joint ∩ jointBox μLo μHi SLo SHi = C_joint := Set.inter_eq_left.mpr h_box
  have hbound := joint_box_dual_sInf_lower_bound hA₂ (hinter.symm ▸ h_ne) hC_sub
    (fun θ hθ ↦ hf θ (hinter ▸ hθ)) hlam hu hY
  rwa [hinter] at hbound

end Papers.arxiv_2610_34493
