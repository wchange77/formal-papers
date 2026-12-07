module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.MdpNotation

/-!
# $L^2(\rho)$ Inner Product, Adjoints, Advantage Norm, and $\gamma = 1$ Laplacian Inverse

Weighted $L^2(\rho)$ inner product $\langle f, g\rangle_{L^2(\rho)} = f^\top \diag(\rho) g$,
matrix adjoint $M^\ast = \diag(\rho)^{-1} M^\top \diag(\rho)$, advantage inner product and seminorm
$\langle f, g\rangle_A$, $\norm{f}_A^2$, the zero-mean subspace $L^2_0(\rho)$, and invertibility of
$\Delta = I - P_{\pi_0}$ on $L^2_0(\rho)$ at $\gamma = 1$ via `IsUnichain.deviationMatrix`.

## Main declarations

- `Papers.arxiv_2502_10790.diagRho`, `Papers.arxiv_2502_10790.diagRhoInv`,
  `Papers.arxiv_2502_10790.diagRhoSqrt`, `Papers.arxiv_2502_10790.diagRhoInvSqrt`,
  `Papers.arxiv_2502_10790.diagStateRho`: diagonal density weighting matrices.
- `Papers.arxiv_2502_10790.l2RhoInner`, `Papers.arxiv_2502_10790.l2RhoNormSq`,
  `Papers.arxiv_2502_10790.l2RhoAdjoint`: $L^2(\rho)$ geometry and adjoints.
- `Papers.arxiv_2502_10790.policyAvg`, `Papers.arxiv_2502_10790.advProjDiff`,
  `Papers.arxiv_2502_10790.advInner`, `Papers.arxiv_2502_10790.advNormSq`: advantage
  seminorm and quadratic form.
- `Papers.arxiv_2502_10790.IsZeroMean`, `Papers.arxiv_2502_10790.laplacianOneInv`,
  `Papers.arxiv_2502_10790.qValueOne`: $L^2_0(\rho)$ and inverse of $\Delta = I - P_{\pi_0}$.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 2.1 (`L328-393`).

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section DiagonalDensityMatrices

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Diagonal state-action density matrix `diag(ρ)`. -/
def diagRho (ρ : S × A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal ρ

/-- Definitional formula for `diagRho`. -/
lemma diagRho_def (ρ : S × A → ℝ) : diagRho ρ = Matrix.diagonal ρ := (rfl)

/-- Entrywise evaluation of `diagRho`. -/
@[simp, grind =]
lemma diagRho_apply (ρ : S × A → ℝ) (i j : S × A) :
    diagRho ρ i j = if i = j then ρ i else 0 :=
  Matrix.diagonal_apply ρ i j

/-- Inverse diagonal state-action density matrix `diag(ρ)⁻¹`. -/
noncomputable def diagRhoInv (ρ : S × A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal fun sa ↦ (ρ sa)⁻¹

/-- Definitional formula for `diagRhoInv`. -/
lemma diagRhoInv_def (ρ : S × A → ℝ) :
    diagRhoInv ρ = Matrix.diagonal fun sa ↦ (ρ sa)⁻¹ := (rfl)

/-- Entrywise evaluation of `diagRhoInv`. -/
@[simp, grind =]
lemma diagRhoInv_apply (ρ : S × A → ℝ) (i j : S × A) :
    diagRhoInv ρ i j = if i = j then (ρ i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun sa ↦ (ρ sa)⁻¹) i j

/-- Square-root diagonal density matrix `diag(ρ)^{1/2}`. -/
noncomputable def diagRhoSqrt (ρ : S × A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal fun sa ↦ Real.sqrt (ρ sa)

/-- Definitional formula for `diagRhoSqrt`. -/
lemma diagRhoSqrt_def (ρ : S × A → ℝ) :
    diagRhoSqrt ρ = Matrix.diagonal fun sa ↦ Real.sqrt (ρ sa) := (rfl)

/-- Entrywise evaluation of `diagRhoSqrt`. -/
@[simp, grind =]
lemma diagRhoSqrt_apply (ρ : S × A → ℝ) (i j : S × A) :
    diagRhoSqrt ρ i j = if i = j then Real.sqrt (ρ i) else 0 :=
  Matrix.diagonal_apply (fun sa ↦ Real.sqrt (ρ sa)) i j

/-- Inverse square-root diagonal density matrix `diag(ρ)^{-1/2}`. -/
noncomputable def diagRhoInvSqrt (ρ : S × A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal fun sa ↦ (Real.sqrt (ρ sa))⁻¹

/-- Definitional formula for `diagRhoInvSqrt`. -/
lemma diagRhoInvSqrt_def (ρ : S × A → ℝ) :
    diagRhoInvSqrt ρ = Matrix.diagonal fun sa ↦ (Real.sqrt (ρ sa))⁻¹ := (rfl)

/-- Entrywise evaluation of `diagRhoInvSqrt`. -/
@[simp, grind =]
lemma diagRhoInvSqrt_apply (ρ : S × A → ℝ) (i j : S × A) :
    diagRhoInvSqrt ρ i j = if i = j then (Real.sqrt (ρ i))⁻¹ else 0 :=
  Matrix.diagonal_apply (fun sa ↦ (Real.sqrt (ρ sa))⁻¹) i j

/-- Diagonal state marginal density matrix `diag(ρ_S)`. -/
def diagStateRho (ρS : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal ρS

/-- Definitional formula for `diagStateRho`. -/
lemma diagStateRho_def (ρS : S → ℝ) : diagStateRho ρS = Matrix.diagonal ρS := (rfl)

/-- Entrywise evaluation of `diagStateRho`. -/
@[simp, grind =]
lemma diagStateRho_apply (ρS : S → ℝ) (s s' : S) :
    diagStateRho ρS s s' = if s = s' then ρS s else 0 :=
  Matrix.diagonal_apply ρS s s'

/-- `diagRho ρ` is symmetric. -/
lemma diagRho_transpose (ρ : S × A → ℝ) : (diagRho ρ)ᵀ = diagRho ρ := by
  ext i j
  simp only [Matrix.transpose_apply, diagRho_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- `diagRhoInv ρ` is symmetric. -/
lemma diagRhoInv_transpose (ρ : S × A → ℝ) : (diagRhoInv ρ)ᵀ = diagRhoInv ρ := by
  ext i j
  simp only [Matrix.transpose_apply, diagRhoInv_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- `diagRhoSqrt ρ` is symmetric. -/
lemma diagRhoSqrt_transpose (ρ : S × A → ℝ) : (diagRhoSqrt ρ)ᵀ = diagRhoSqrt ρ := by
  ext i j
  simp only [Matrix.transpose_apply, diagRhoSqrt_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- `diagRhoInvSqrt ρ` is symmetric. -/
lemma diagRhoInvSqrt_transpose (ρ : S × A → ℝ) : (diagRhoInvSqrt ρ)ᵀ = diagRhoInvSqrt ρ := by
  ext i j
  simp only [Matrix.transpose_apply, diagRhoInvSqrt_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- `diagStateRho ρS` is symmetric. -/
lemma diagStateRho_transpose (ρS : S → ℝ) : (diagStateRho ρS)ᵀ = diagStateRho ρS := by
  ext i j
  simp only [Matrix.transpose_apply, diagStateRho_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

variable [Fintype S] [Fintype A]

/-- `diag(ρ) * diag(ρ)⁻¹ = I` when `ρ` is nowhere zero. -/
theorem diagRho_mul_diagRhoInv {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) :
    diagRho ρ * diagRhoInv ρ = 1 := by
  ext i j
  simp only [diagRho_def, diagRhoInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · exact mul_inv_cancel₀ (hρ i)
  · rfl

/-- `diag(ρ)⁻¹ * diag(ρ) = I` when `ρ` is nowhere zero. -/
theorem diagRhoInv_mul_diagRho {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) :
    diagRhoInv ρ * diagRho ρ = 1 := by
  ext i j
  simp only [diagRho_def, diagRhoInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · exact inv_mul_cancel₀ (hρ i)
  · rfl

/-- Invertibility of `diagRho ρ` when `ρ` is nowhere zero. -/
theorem isUnit_diagRho {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) : IsUnit (diagRho ρ) :=
  ⟨⟨diagRho ρ, diagRhoInv ρ, diagRho_mul_diagRhoInv hρ, diagRhoInv_mul_diagRho hρ⟩, rfl⟩

/-- Matrix inverse of `diagRho ρ` equals `diagRhoInv ρ`. -/
theorem diagRho_inv_eq {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) :
    (diagRho ρ)⁻¹ = diagRhoInv ρ :=
  Matrix.inv_eq_right_inv (diagRho_mul_diagRhoInv hρ)

/-- `diag(ρ)^{1/2} * diag(ρ)^{1/2} = diag(ρ)` for nonnegative `ρ`. -/
theorem diagRhoSqrt_mul_diagRhoSqrt {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) :
    diagRhoSqrt ρ * diagRhoSqrt ρ = diagRho ρ := by
  ext i j
  simp only [diagRhoSqrt_def, diagRho_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · exact Real.mul_self_sqrt (hρ i)
  · rfl

/-- `diag(ρ)^{-1/2} * diag(ρ)^{-1/2} = diag(ρ)⁻¹` for nonnegative `ρ`. -/
theorem diagRhoInvSqrt_mul_diagRhoInvSqrt {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) :
    diagRhoInvSqrt ρ * diagRhoInvSqrt ρ = diagRhoInv ρ := by
  ext i j
  simp only [diagRhoInvSqrt_def, diagRhoInv_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs with hij
  · rw [← mul_inv, Real.mul_self_sqrt (hρ i)]
  · rfl

/-- `diag(ρ)^{1/2} * diag(ρ)^{-1/2} = I` for strictly positive `ρ`. -/
theorem diagRhoSqrt_mul_diagRhoInvSqrt {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    diagRhoSqrt ρ * diagRhoInvSqrt ρ = 1 := by
  ext i j
  simp only [diagRhoSqrt_def, diagRhoInvSqrt_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hρ i)).ne'
  · rfl

/-- `diag(ρ)^{-1/2} * diag(ρ)^{1/2} = I` for strictly positive `ρ`. -/
theorem diagRhoInvSqrt_mul_diagRhoSqrt {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    diagRhoInvSqrt ρ * diagRhoSqrt ρ = 1 := by
  ext i j
  simp only [diagRhoInvSqrt_def, diagRhoSqrt_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hρ i)).ne'
  · rfl

/-- `diag(ρ)^{-1/2} * diag(ρ) = diag(ρ)^{1/2}` for strictly positive `ρ`. -/
theorem diagRhoInvSqrt_mul_diagRho {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    diagRhoInvSqrt ρ * diagRho ρ = diagRhoSqrt ρ := by
  rw [← diagRhoSqrt_mul_diagRhoSqrt fun sa ↦ (hρ sa).le, ← Matrix.mul_assoc,
    diagRhoInvSqrt_mul_diagRhoSqrt hρ, Matrix.one_mul]

/-- `diag(ρ) * diag(ρ)^{-1/2} = diag(ρ)^{1/2}` for strictly positive `ρ`. -/
theorem diagRho_mul_diagRhoInvSqrt {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    diagRho ρ * diagRhoInvSqrt ρ = diagRhoSqrt ρ := by
  rw [← diagRhoSqrt_mul_diagRhoSqrt fun sa ↦ (hρ sa).le, Matrix.mul_assoc,
    diagRhoSqrt_mul_diagRhoInvSqrt hρ, Matrix.mul_one]

end DiagonalDensityMatrices

section L2RhoInnerAndAdjoint

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Weighted inner product `⟨f, g⟩_{L²(ρ)} = ∑ sa, ρ sa * f sa * g sa`. -/
def l2RhoInner (ρ : S × A → ℝ) (f g : S × A → ℝ) : ℝ :=
  ∑ sa : S × A, ρ sa * f sa * g sa

/-- Definitional formula for `l2RhoInner`. -/
lemma l2RhoInner_def (ρ : S × A → ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ f g = ∑ sa : S × A, ρ sa * f sa * g sa := (rfl)

/-- Squared $L^2(\rho)$ norm `‖f‖²_{L²(ρ)} = ⟨f, f⟩_{L²(ρ)}`. -/
def l2RhoNormSq (ρ : S × A → ℝ) (f : S × A → ℝ) : ℝ :=
  l2RhoInner ρ f f

/-- Definitional formula for `l2RhoNormSq`. -/
lemma l2RhoNormSq_def (ρ : S × A → ℝ) (f : S × A → ℝ) :
    l2RhoNormSq ρ f = ∑ sa : S × A, ρ sa * f sa ^ 2 := by
  simp [l2RhoNormSq, l2RhoInner, sq, mul_assoc]

/-- Quadratic-form expression `⟨f, g⟩_{L²(ρ)} = f ⬝ᵥ (diag(ρ) *ᵥ g)`. -/
theorem l2RhoInner_eq_dotProduct_diagRho_mulVec [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ f g = f ⬝ᵥ (diagRho ρ *ᵥ g) := by
  simp only [l2RhoInner_def, dotProduct, Matrix.mulVec, diagRho_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Symmetry of `l2RhoInner`. -/
lemma l2RhoInner_comm (ρ f g : S × A → ℝ) : l2RhoInner ρ f g = l2RhoInner ρ g f := by
  simp only [l2RhoInner_def]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

@[simp]
lemma l2RhoInner_zero_left (ρ g : S × A → ℝ) : l2RhoInner ρ 0 g = 0 := by
  simp [l2RhoInner_def]

@[simp]
lemma l2RhoInner_zero_right (ρ f : S × A → ℝ) : l2RhoInner ρ f 0 = 0 := by
  simp [l2RhoInner_def]

/-- Left additivity of `l2RhoInner`. -/
lemma l2RhoInner_add_left (ρ f₁ f₂ g : S × A → ℝ) :
    l2RhoInner ρ (f₁ + f₂) g = l2RhoInner ρ f₁ g + l2RhoInner ρ f₂ g := by
  simp only [l2RhoInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Right additivity of `l2RhoInner`. -/
lemma l2RhoInner_add_right (ρ f g₁ g₂ : S × A → ℝ) :
    l2RhoInner ρ f (g₁ + g₂) = l2RhoInner ρ f g₁ + l2RhoInner ρ f g₂ := by
  simp only [l2RhoInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Left homogeneity of `l2RhoInner`. -/
lemma l2RhoInner_smul_left (ρ : S × A → ℝ) (c : ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ (c • f) g = c * l2RhoInner ρ f g := by
  simp only [l2RhoInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Right homogeneity of `l2RhoInner`. -/
lemma l2RhoInner_smul_right (ρ : S × A → ℝ) (c : ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ f (c • g) = c * l2RhoInner ρ f g := by
  simp only [l2RhoInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Left linearity under subtraction for `l2RhoInner`. -/
lemma l2RhoInner_sub_left (ρ f₁ f₂ g : S × A → ℝ) :
    l2RhoInner ρ (f₁ - f₂) g = l2RhoInner ρ f₁ g - l2RhoInner ρ f₂ g := by
  rw [sub_eq_add_neg, l2RhoInner_add_left, show -f₂ = (-1 : ℝ) • f₂ by simp,
    l2RhoInner_smul_left]
  ring

/-- Right linearity under subtraction for `l2RhoInner`. -/
lemma l2RhoInner_sub_right (ρ f g₁ g₂ : S × A → ℝ) :
    l2RhoInner ρ f (g₁ - g₂) = l2RhoInner ρ f g₁ - l2RhoInner ρ f g₂ := by
  rw [sub_eq_add_neg, l2RhoInner_add_right, show -g₂ = (-1 : ℝ) • g₂ by simp,
    l2RhoInner_smul_right]
  ring

/-- Nonnegativity of `l2RhoNormSq` for nonnegative weights `ρ`. -/
theorem l2RhoNormSq_nonneg {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (f : S × A → ℝ) :
    0 ≤ l2RhoNormSq ρ f := by
  rw [l2RhoNormSq_def]
  exact Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hρ sa) (sq_nonneg (f sa))

/-- Positive definiteness of `l2RhoNormSq` when `ρ` is strictly positive everywhere. -/
theorem l2RhoNormSq_eq_zero_iff {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {f : S × A → ℝ} :
    l2RhoNormSq ρ f = 0 ↔ f = 0 := by
  have hnonneg : ∀ sa ∈ (Finset.univ : Finset (S × A)), 0 ≤ ρ sa * f sa ^ 2 :=
    fun sa _ ↦ mul_nonneg (hρ sa).le (sq_nonneg (f sa))
  rw [l2RhoNormSq_def, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h
    ext sa
    have hsa := h sa (Finset.mem_univ sa)
    rcases mul_eq_zero.mp hsa with h0 | h0
    · exact absurd h0 (hρ sa).ne'
    · exact sq_eq_zero_iff.mp h0
  · intro hf sa _
    simp [hf]

/-- Expansion of `l2RhoNormSq ρ (f - g)`. -/
theorem l2RhoNormSq_sub_eq (ρ f g : S × A → ℝ) :
    l2RhoNormSq ρ (f - g) = l2RhoNormSq ρ f - 2 * l2RhoInner ρ f g + l2RhoNormSq ρ g := by
  simp only [l2RhoNormSq, l2RhoInner_sub_left, l2RhoInner_sub_right, l2RhoInner_comm ρ g f]
  ring

/-- Cauchy–Schwarz inequality in `L²(ρ)`. -/
theorem l2RhoInner_sq_le_mul {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (f g : S × A → ℝ) :
    l2RhoInner ρ f g ^ 2 ≤ l2RhoNormSq ρ f * l2RhoNormSq ρ g := by
  let u : S × A → ℝ := fun sa ↦ Real.sqrt (ρ sa) * f sa
  let v : S × A → ℝ := fun sa ↦ Real.sqrt (ρ sa) * g sa
  have huv : l2RhoInner ρ f g = ∑ sa, u sa * v sa := by
    simp only [l2RhoInner_def, u, v]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    calc ρ sa * f sa * g sa
        = (Real.sqrt (ρ sa) * Real.sqrt (ρ sa)) * f sa * g sa := by
            rw [Real.mul_self_sqrt (hρ sa)]
      _ = (Real.sqrt (ρ sa) * f sa) * (Real.sqrt (ρ sa) * g sa) := by ring
  have hu : l2RhoNormSq ρ f = ∑ sa, u sa ^ 2 := by
    simp only [l2RhoNormSq_def, u]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    calc ρ sa * f sa ^ 2 = (Real.sqrt (ρ sa) * Real.sqrt (ρ sa)) * f sa ^ 2 := by
            rw [Real.mul_self_sqrt (hρ sa)]
      _ = (Real.sqrt (ρ sa) * f sa) ^ 2 := by ring
  have hv : l2RhoNormSq ρ g = ∑ sa, v sa ^ 2 := by
    simp only [l2RhoNormSq_def, v]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    calc ρ sa * g sa ^ 2 = (Real.sqrt (ρ sa) * Real.sqrt (ρ sa)) * g sa ^ 2 := by
            rw [Real.mul_self_sqrt (hρ sa)]
      _ = (Real.sqrt (ρ sa) * g sa) ^ 2 := by ring
  rw [huv, hu, hv]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- A row-stochastic matrix with stationary distribution `ρ` is non-expansive on `L²(ρ)`. -/
theorem l2RhoNormSq_mulVec_le_of_isStationary {M : Matrix (S × A) (S × A) ℝ}
    (hM : IsStochasticMatrix M) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa)
    (hstat : IsStationaryMeasure M ρ) (f : S × A → ℝ) :
    l2RhoNormSq ρ (M *ᵥ f) ≤ l2RhoNormSq ρ f := by
  have hrow : ∀ i : S × A, ((M *ᵥ f) i) ^ 2 ≤ (M *ᵥ (fun j ↦ f j ^ 2)) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ Real.sqrt (M i j)) (fun j ↦ Real.sqrt (M i j) * f j)
    have h1 : (∑ j : S × A, Real.sqrt (M i j) * (Real.sqrt (M i j) * f j)) =
        ∑ j : S × A, M i j * f j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hM.nonneg i j)]
    have h2 : ∑ j : S × A, (Real.sqrt (M i j)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hM.nonneg i _)]
      exact hM.row_sum i
    have h3 : ∑ j : S × A, (Real.sqrt (M i j) * f j) ^ 2 = ∑ j : S × A, M i j * f j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hM.nonneg i j)]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  calc l2RhoNormSq ρ (M *ᵥ f)
      = ∑ i : S × A, ρ i * ((M *ᵥ f) i) ^ 2 := l2RhoNormSq_def ρ _
    _ ≤ ∑ i : S × A, ρ i * (M *ᵥ (fun j ↦ f j ^ 2)) i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hρ i)
    _ = ∑ j : S × A, (ρ ᵥ* M) j * f j ^ 2 := by
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : S × A, ρ j * f j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [congrFun hstat j]
    _ = l2RhoNormSq ρ f := (l2RhoNormSq_def ρ f).symm

/-- Adjoint of `M` on `L²(ρ)`: `M* = diag(ρ)⁻¹ Mᵀ diag(ρ)`. -/
noncomputable def l2RhoAdjoint [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) : Matrix (S × A) (S × A) ℝ :=
  diagRhoInv ρ * Mᵀ * diagRho ρ

/-- Definitional formula for `l2RhoAdjoint`. -/
lemma l2RhoAdjoint_def [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ M = diagRhoInv ρ * Mᵀ * diagRho ρ := (rfl)

/-- Entrywise evaluation of `l2RhoAdjoint`. -/
@[simp, grind =]
lemma l2RhoAdjoint_apply [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) (i j : S × A) :
    l2RhoAdjoint ρ M i j = (ρ i)⁻¹ * M j i * ρ j := by
  simp [l2RhoAdjoint, Matrix.mul_apply]

/-- Adjoint identity `⟨f, M *ᵥ g⟩_{L²(ρ)} = ⟨M* *ᵥ f, g⟩_{L²(ρ)}`. -/
theorem l2RhoInner_mulVec_right [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (M : Matrix (S × A) (S × A) ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ f (M *ᵥ g) = l2RhoInner ρ (l2RhoAdjoint ρ M *ᵥ f) g := by
  simp only [l2RhoInner_def, Matrix.mulVec, dotProduct, l2RhoAdjoint_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hri := hρ i
  have hrj := hρ j
  field_simp [hri, hrj]

/-- Adjoint identity `⟨M *ᵥ f, g⟩_{L²(ρ)} = ⟨f, M* *ᵥ g⟩_{L²(ρ)}`. -/
theorem l2RhoInner_mulVec_left [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (M : Matrix (S × A) (S × A) ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ (M *ᵥ f) g = l2RhoInner ρ f (l2RhoAdjoint ρ M *ᵥ g) := by
  rw [l2RhoInner_comm, l2RhoInner_mulVec_right hρ M g f, l2RhoInner_comm]

@[simp]
theorem l2RhoAdjoint_one [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) :
    l2RhoAdjoint ρ (1 : Matrix (S × A) (S × A) ℝ) = 1 := by
  rw [l2RhoAdjoint_def, Matrix.transpose_one, Matrix.mul_one, diagRhoInv_mul_diagRho hρ]

/-- Additivity of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_add [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (M N : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ (M + N) = l2RhoAdjoint ρ M + l2RhoAdjoint ρ N := by
  simp only [l2RhoAdjoint_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Subtraction linearity of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_sub [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (M N : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ (M - N) = l2RhoAdjoint ρ M - l2RhoAdjoint ρ N := by
  simp only [l2RhoAdjoint_def, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar homogeneity of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_smul [DecidableEq S] [DecidableEq A]
    (ρ : S × A → ℝ) (c : ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ (c • M) = c • l2RhoAdjoint ρ M := by
  simp only [l2RhoAdjoint_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Anti-multiplicativity `(M * N)* = N* * M*` of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_mul [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (M N : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ (M * N) = l2RhoAdjoint ρ N * l2RhoAdjoint ρ M := by
  rw [l2RhoAdjoint_def, l2RhoAdjoint_def, l2RhoAdjoint_def, Matrix.transpose_mul]
  calc diagRhoInv ρ * (Nᵀ * Mᵀ) * diagRho ρ
      = diagRhoInv ρ * Nᵀ * (diagRho ρ * diagRhoInv ρ) * Mᵀ * diagRho ρ := by
          rw [diagRho_mul_diagRhoInv hρ]
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = (diagRhoInv ρ * Nᵀ * diagRho ρ) * (diagRhoInv ρ * Mᵀ * diagRho ρ) := by
          simp only [Matrix.mul_assoc]

/-- Involution `(M*)* = M` of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_l2RhoAdjoint [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (M : Matrix (S × A) (S × A) ℝ) :
    l2RhoAdjoint ρ (l2RhoAdjoint ρ M) = M := by
  ext i j
  simp only [l2RhoAdjoint_apply]
  have hri := hρ i
  have hrj := hρ j
  field_simp [hri, hrj]

/-- Inverse commutation `(M⁻¹)* = (M*)⁻¹` of `l2RhoAdjoint`. -/
theorem l2RhoAdjoint_inv [DecidableEq S] [DecidableEq A]
    {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) {M : Matrix (S × A) (S × A) ℝ} (hM : IsUnit M) :
    l2RhoAdjoint ρ M⁻¹ = (l2RhoAdjoint ρ M)⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← l2RhoAdjoint_mul hρ M⁻¹ M, Matrix.nonsing_inv_mul M hdet, l2RhoAdjoint_one hρ]

end L2RhoInnerAndAdjoint

section AdvantageNorm

section PolicyAvgDefs

variable {S A : Type*} [Fintype A]

/-- Policy expectation `(π₀ f)(s) = ∑ a, π₀(a | s) f(s, a)`. -/
def policyAvg (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π₀ s a * f (s, a)

/-- Definitional formula for `policyAvg`. -/
lemma policyAvg_def (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) :
    policyAvg π₀ f s = ∑ a : A, π₀ s a * f (s, a) := (rfl)

/-- Matrix-vector form `policyAvg π₀ f = policyMatrix π₀ *ᵥ f`. -/
lemma policyAvg_eq_policyMatrix_mulVec [Fintype S] [DecidableEq S]
    (π₀ : Matrix S A ℝ) (f : S × A → ℝ) :
    policyAvg π₀ f = policyMatrix π₀ *ᵥ f := by
  ext s
  simp only [policyAvg_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, policyMatrix_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hus; simp [Ne.symm hus]
  · simp

/-- Centered action deviation `f(s, a) - E_{a' ~ π₀(s)}[f(s, a')]`. -/
def advProjDiff (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (sa : S × A) : ℝ :=
  f sa - policyAvg π₀ f sa.1

/-- Definitional formula for `advProjDiff`. -/
lemma advProjDiff_def (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (sa : S × A) :
    advProjDiff π₀ f sa = f sa - policyAvg π₀ f sa.1 := (rfl)

/-- Additivity of `advProjDiff`. -/
lemma advProjDiff_add (π₀ : Matrix S A ℝ) (f g : S × A → ℝ) :
    advProjDiff π₀ (f + g) = advProjDiff π₀ f + advProjDiff π₀ g := by
  ext ⟨s, a⟩
  simp [advProjDiff_def, policyAvg_def, mul_add, Finset.sum_add_distrib]
  ring

/-- Linearity under subtraction for `advProjDiff`. -/
lemma advProjDiff_sub (π₀ : Matrix S A ℝ) (f g : S × A → ℝ) :
    advProjDiff π₀ (f - g) = advProjDiff π₀ f - advProjDiff π₀ g := by
  ext ⟨s, a⟩
  simp [advProjDiff_def, policyAvg_def, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Scalar homogeneity of `advProjDiff`. -/
lemma advProjDiff_smul (π₀ : Matrix S A ℝ) (c : ℝ) (f : S × A → ℝ) :
    advProjDiff π₀ (c • f) = c • advProjDiff π₀ f := by
  ext ⟨s, a⟩
  simp only [advProjDiff_def, policyAvg_def, Pi.smul_apply, smul_eq_mul]
  calc c * f (s, a) - ∑ x : A, π₀ s x * (c * f (s, x))
      = c * f (s, a) - c * ∑ x : A, π₀ s x * f (s, x) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = c * (f (s, a) - ∑ x : A, π₀ s x * f (s, x)) := by ring

/-- `advProjDiff π₀` vanishes on constant functions when `π₀` is row-stochastic. -/
lemma advProjDiff_const (π₀ : Matrix S A ℝ) (hπ₀ : IsStochasticMatrix π₀) (c : ℝ) :
    advProjDiff π₀ (fun _ ↦ c) = 0 := by
  ext ⟨s, a⟩
  simp [advProjDiff_def, policyAvg_def, ← Finset.sum_mul, hπ₀.row_sum s]

/-- Shifting a function by a constant preserves `advProjDiff π₀`. -/
lemma advProjDiff_add_const (π₀ : Matrix S A ℝ) (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (c : ℝ) :
    advProjDiff π₀ (fun sa ↦ f sa + c) = advProjDiff π₀ f := by
  have heq : (fun sa ↦ f sa + c) = f + (fun _ ↦ c) := rfl
  rw [heq, advProjDiff_add, advProjDiff_const π₀ hπ₀ c, add_zero]

end PolicyAvgDefs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- On `Q^{π₀}_r`, `advProjDiff π₀` equals `advantageFunction P r γ π₀`. -/
theorem advProjDiff_qValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) :
    advProjDiff π₀ (qValue P r γ π₀) = advantageFunction P r γ π₀ := by
  ext ⟨s, a⟩
  rw [advProjDiff_def, advantageFunction_apply, policyAvg_def,
    ← valueFunction_eq_sum_policy_mul_qValue hP r hγ₀ hγ₁ hπ₀ s]

/-- Advantage inner product `⟨f, g⟩_A = ⟨advProjDiff π₀ f, advProjDiff π₀ g⟩_{L²(ρ)}`. -/
def advInner (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) (f g : S × A → ℝ) : ℝ :=
  l2RhoInner ρ (advProjDiff π₀ f) (advProjDiff π₀ g)

/-- Definitional formula for `advInner`. -/
lemma advInner_def (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) (f g : S × A → ℝ) :
    advInner ρ π₀ f g = l2RhoInner ρ (advProjDiff π₀ f) (advProjDiff π₀ g) := (rfl)

/-- Squared advantage seminorm `‖f‖_A² = ⟨f, f⟩_A`. -/
def advNormSq (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) (f : S × A → ℝ) : ℝ :=
  advInner ρ π₀ f f

/-- Definitional formula for `advNormSq`. -/
lemma advNormSq_def (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) (f : S × A → ℝ) :
    advNormSq ρ π₀ f = l2RhoNormSq ρ (advProjDiff π₀ f) := (rfl)

/-- Nonnegativity of `advNormSq` for nonnegative weights `ρ`. -/
theorem advNormSq_nonneg {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (π₀ : Matrix S A ℝ)
    (f : S × A → ℝ) : 0 ≤ advNormSq ρ π₀ f :=
  l2RhoNormSq_nonneg hρ _

/-- Shifting by a constant preserves `advNormSq`. -/
theorem advNormSq_add_const (ρ : S × A → ℝ) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (c : ℝ) :
    advNormSq ρ π₀ (fun sa ↦ f sa + c) = advNormSq ρ π₀ f := by
  rw [advNormSq_def, advProjDiff_add_const π₀ hπ₀ f c, ← advNormSq_def]

/-- Expansion of `advNormSq ρ π₀ (f - g)`. -/
theorem advNormSq_sub_eq (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) (f g : S × A → ℝ) :
    advNormSq ρ π₀ (f - g) =
      advNormSq ρ π₀ f - 2 * advInner ρ π₀ f g + advNormSq ρ π₀ g := by
  simp only [advNormSq_def, advInner_def, advProjDiff_sub, l2RhoNormSq_sub_eq]

/-- Advantage seminorm of `Q^{π₀}_r` equals the `L²(ρ)` norm of `A^{π₀}_r`. -/
theorem advNormSq_qValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) :
    advNormSq ρ π₀ (qValue P r γ π₀) = l2RhoNormSq ρ (advantageFunction P r γ π₀) := by
  rw [advNormSq_def, advProjDiff_qValue hP r hγ₀ hγ₁ hπ₀]

/-- Variance decomposition of `advInner ρ π₀ f g` into `L²(ρ)` minus state-marginal policy
averages. -/
theorem advInner_eq_sub {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f g : S × A → ℝ) :
    advInner ρ π₀ f g =
      l2RhoInner ρ f g -
        ∑ s : S, stationaryStateMarginal ρ s * policyAvg π₀ f s * policyAvg π₀ g s := by
  have hdis : ∀ s a, ρ (s, a) = stationaryStateMarginal ρ s * π₀ s a :=
    stationaryDist_eq_marginal_mul_policy hπ₀ hstat
  have hcross1 : ∑ sa : S × A, ρ sa * f sa * policyAvg π₀ g sa.1 =
      ∑ s : S, stationaryStateMarginal ρ s * policyAvg π₀ f s * policyAvg π₀ g s := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [hdis s, policyAvg_def]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hcross2 : ∑ sa : S × A, ρ sa * policyAvg π₀ f sa.1 * g sa =
      ∑ s : S, stationaryStateMarginal ρ s * policyAvg π₀ f s * policyAvg π₀ g s := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [hdis s, policyAvg_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hcross3 : ∑ sa : S × A, ρ sa * policyAvg π₀ f sa.1 * policyAvg π₀ g sa.1 =
      ∑ s : S, stationaryStateMarginal ρ s * policyAvg π₀ f s * policyAvg π₀ g s := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [hdis s]
    have hrow : (∑ a : A, π₀ s a) = 1 := hπ₀.row_sum s
    have hsum : ∑ a : A, stationaryStateMarginal ρ s * π₀ s a * policyAvg π₀ f s *
          policyAvg π₀ g s =
        (∑ a : A, π₀ s a) * stationaryStateMarginal ρ s * policyAvg π₀ f s *
          policyAvg π₀ g s := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum, hrow, one_mul]
  have hterm : (∑ sa : S × A, ρ sa * (f sa - policyAvg π₀ f sa.1) *
        (g sa - policyAvg π₀ g sa.1)) =
      ∑ sa : S × A, (ρ sa * f sa * g sa - ρ sa * f sa * policyAvg π₀ g sa.1 -
        ρ sa * policyAvg π₀ f sa.1 * g sa +
        ρ sa * policyAvg π₀ f sa.1 * policyAvg π₀ g sa.1) :=
    Finset.sum_congr rfl fun sa _ ↦ by ring
  rw [advInner_def, l2RhoInner_def]
  simp_rw [advProjDiff_def]
  rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcross1, hcross2, hcross3, ← l2RhoInner_def]
  ring

/-- Variance decomposition `‖f‖_A² = ‖f‖_{L²(ρ)}² - ∑_s ρ_S(s) (π₀ f)(s)²`. -/
theorem advNormSq_eq_sub {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    advNormSq ρ π₀ f =
      l2RhoNormSq ρ f - ∑ s : S, stationaryStateMarginal ρ s * (policyAvg π₀ f s) ^ 2 := by
  simpa [advNormSq, l2RhoNormSq, sq, mul_assoc] using advInner_eq_sub hπ₀ hstat f f

/-- The advantage seminorm is bounded above by the `L²(ρ)` norm. -/
theorem advNormSq_le_l2RhoNormSq {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    advNormSq ρ π₀ f ≤ l2RhoNormSq ρ f := by
  rw [advNormSq_eq_sub hπ₀ hstat f]
  refine sub_le_self _ (Finset.sum_nonneg fun s _ ↦ ?_)
  rw [stationaryStateMarginal_def]
  exact mul_nonneg (Finset.sum_nonneg fun a _ ↦ hρ (s, a)) (sq_nonneg _)

/-- Matrix quadratic form `⟨f, g⟩_A = fᵀ (diag(ρ) - π₀ᵀ diag(ρ_S) π₀) g`. -/
theorem advInner_eq_quadratic [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    (f g : S × A → ℝ) :
    advInner ρ π₀ f g =
      f ⬝ᵥ ((diagRho ρ -
        (policyMatrix π₀)ᵀ * diagStateRho (stationaryStateMarginal ρ) * policyMatrix π₀) *ᵥ g) := by
  rw [advInner_eq_sub hπ₀ hstat f g, l2RhoInner_eq_dotProduct_diagRho_mulVec]
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← policyAvg_eq_policyMatrix_mulVec,
    ← policyAvg_eq_policyMatrix_mulVec]
  simp only [dotProduct, Matrix.mulVec, diagStateRho_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

end AdvantageNorm

section ZeroMeanDefs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The zero-mean subspace `L²_0(ρ) = {f : S × A → ℝ | ∑ sa, ρ sa * f sa = 0}`. -/
def IsZeroMean (ρ : S × A → ℝ) (f : S × A → ℝ) : Prop :=
  ρ ⬝ᵥ f = 0

/-- Definitional formula for `IsZeroMean`. -/
lemma isZeroMean_def (ρ f : S × A → ℝ) : IsZeroMean ρ f ↔ ρ ⬝ᵥ f = 0 := Iff.rfl

/-- Equivalent `L²(ρ)` orthogonality to `1` characterization of `IsZeroMean`. -/
lemma isZeroMean_iff_l2RhoInner_one (ρ f : S × A → ℝ) :
    IsZeroMean ρ f ↔ l2RhoInner ρ f 1 = 0 := by
  simp [IsZeroMean, dotProduct, l2RhoInner_def]

end ZeroMeanDefs

section ZeroMeanAndLaplacianOne

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- At `γ = 1`, `laplacian P 1 π₀ = 1 - stateActionTransition P π₀`. -/
lemma laplacian_one_eq_one_sub (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ) :
    laplacian P 1 π₀ = (1 : Matrix (S × A) (S × A) ℝ) - stateActionTransition P π₀ := by
  rw [laplacian_def, one_smul]

variable [Fintype S] [Fintype A]

/-- Inverse of `Δ = I - P_{π₀}` on `L²_0(ρ)` at `γ = 1`, defined via the unichain deviation
matrix of `stateActionTransition P π₀`. -/
noncomputable def laplacianOneInv [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) : Matrix (S × A) (S × A) ℝ :=
  (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).deviationMatrix

/-- Definitional formula for `laplacianOneInv`. -/
lemma laplacianOneInv_def [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    laplacianOneInv hP hπ₀ hIrr =
      (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).deviationMatrix := (rfl)

/-- `Δ₁ *ᵥ g` always lies in `L²_0(ρ)`. -/
theorem isZeroMean_laplacian_one_mulVec [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (g : S × A → ℝ) :
    IsZeroMean (stationaryDist hP hπ₀ hIrr) (laplacian P 1 π₀ *ᵥ g) := by
  rw [isZeroMean_def, Matrix.dotProduct_mulVec, laplacian_one_eq_one_sub, Matrix.vecMul_sub,
    Matrix.vecMul_one]
  have hstat : stationaryDist hP hπ₀ hIrr ᵥ* stateActionTransition P π₀ =
      stationaryDist hP hπ₀ hIrr := isStationaryMeasure_stationaryDist hP hπ₀ hIrr
  rw [hstat, sub_self, zero_dotProduct]

/-- `laplacianOneInv *ᵥ f` always lies in `L²_0(ρ)`. -/
theorem isZeroMean_laplacianOneInv_mulVec [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (f : S × A → ℝ) :
    IsZeroMean (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr *ᵥ f) := by
  rw [isZeroMean_def, Matrix.dotProduct_mulVec, stationaryDist_def, laplacianOneInv_def,
    Matrix.IsUnichain.stationary_vecMul_deviationMatrix, zero_dotProduct]

/-- Right inverse identity `Δ₁ *ᵥ (Δ₁⁻¹ *ᵥ f) = f` on `L²_0(ρ)`. -/
theorem laplacian_one_mulVec_laplacianOneInv [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) {f : S × A → ℝ}
    (hf : IsZeroMean (stationaryDist hP hπ₀ hIrr) f) :
    laplacian P 1 π₀ *ᵥ (laplacianOneInv hP hπ₀ hIrr *ᵥ f) = f := by
  rw [laplacian_one_eq_one_sub, laplacianOneInv_def,
    Matrix.IsUnichain.one_sub_mulVec_deviationMatrix_mulVec]
  rw [isZeroMean_def, stationaryDist_def] at hf
  rw [hf, zero_smul, sub_zero]

/-- Left inverse identity `Δ₁⁻¹ *ᵥ (Δ₁ *ᵥ g) = g` on `L²_0(ρ)`. -/
theorem laplacianOneInv_mulVec_laplacian_one [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) {g : S × A → ℝ}
    (hg : IsZeroMean (stationaryDist hP hπ₀ hIrr) g) :
    laplacianOneInv hP hπ₀ hIrr *ᵥ (laplacian P 1 π₀ *ᵥ g) = g := by
  let hU := hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)
  rw [laplacianOneInv_def, laplacian_one_eq_one_sub, Matrix.mulVec_mulVec,
    hU.deviationMatrix_mul_one_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hmat : hU.stationaryMatrix *ᵥ g = (hU.stationary ⬝ᵥ g) • (1 : S × A → ℝ) := by
    ext sa; simp [Matrix.mulVec, dotProduct]
  rw [isZeroMean_def, stationaryDist_def] at hg
  rw [hmat, hg, zero_smul, sub_zero]

/-- `laplacianOneInv` annihilates constant functions. -/
theorem laplacianOneInv_mulVec_one [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    laplacianOneInv hP hπ₀ hIrr *ᵥ (1 : S × A → ℝ) = 0 :=
  (hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)).deviationMatrix_mulVec_one

/-- The `L²(ρ)`-adjoint of `laplacianOneInv` also annihilates constant functions. -/
theorem l2RhoAdjoint_laplacianOneInv_mulVec_one [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr) *ᵥ
      (1 : S × A → ℝ) = 0 := by
  ext sa
  simp only [Matrix.mulVec, dotProduct, l2RhoAdjoint_apply, Pi.one_apply, mul_one, Pi.zero_apply]
  have hstat : ∑ x : S × A, laplacianOneInv hP hπ₀ hIrr x sa *
      stationaryDist hP hπ₀ hIrr x = 0 := by
    have h0 := congrFun
      (hIrr.isUnichain
        (isStochasticMatrix_stateActionTransition hP hπ₀)).stationary_vecMul_deviationMatrix sa
    simpa [Matrix.vecMul, dotProduct, mul_comm, stationaryDist_def, laplacianOneInv_def] using h0
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hstat, mul_zero]

/-- The `L²(ρ)`-adjoint of `laplacianOneInv` maps all functions into `L²_0(ρ)`. -/
theorem isZeroMean_l2RhoAdjoint_laplacianOneInv_mulVec [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (f : S × A → ℝ) :
    IsZeroMean (stationaryDist hP hπ₀ hIrr)
      (l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr) *ᵥ f) := by
  have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  rw [isZeroMean_iff_l2RhoInner_one,
    ← l2RhoInner_mulVec_right hρ (laplacianOneInv hP hπ₀ hIrr) f 1,
    laplacianOneInv_mulVec_one hP hπ₀ hIrr, l2RhoInner_zero_right]

/-- Zero-mean `Q`-function `Q^{π₀}_r` at `γ = 1` for `r ∈ L²_0(ρ)`: `Δ⁻¹ r` via
`laplacianOneInv`. -/
noncomputable def qValueOne [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (r : S → A → ℝ) : S × A → ℝ :=
  laplacianOneInv hP hπ₀ hIrr *ᵥ Function.uncurry r

/-- Definitional formula for `qValueOne`. -/
lemma qValueOne_def [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (r : S → A → ℝ) :
    qValueOne hP hπ₀ hIrr r = laplacianOneInv hP hπ₀ hIrr *ᵥ Function.uncurry r := (rfl)

/-- Bellman equation `Δ₁ *ᵥ Q^{π₀}_r = r` at `γ = 1` for zero-mean rewards `r ∈ L²_0(ρ)`. -/
theorem laplacian_one_mulVec_qValueOne [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) {r : S → A → ℝ}
    (hr : IsZeroMean (stationaryDist hP hπ₀ hIrr) (Function.uncurry r)) :
    laplacian P 1 π₀ *ᵥ qValueOne hP hπ₀ hIrr r = Function.uncurry r :=
  laplacian_one_mulVec_laplacianOneInv hP hπ₀ hIrr hr

end ZeroMeanAndLaplacianOne

end Papers.arxiv_2502_10790
